#!/usr/bin/env python3
"""
pipeline_template.py -- pre-registered analysis pipeline for the Marginal-Exit
Reversal test (Disclosure Reversal DR1/DR6 and Law III), see prereg_empirical_test.tex.

NOTHING IN THIS FILE IS AN EMPIRICAL RESULT. The script contains no market data.
`--selftest` runs on synthetic data generated inside this file and only checks
that the code does what the pre-registration says.

Usage
-----
  python pipeline_template.py --input panel.csv --arm D --out results.json
  python pipeline_template.py --input panel.parquet --arm T --loss-cap 25
  python pipeline_template.py --selftest

Requirements: Python >= 3.10, numpy, pandas, scipy (pyarrow only for Parquet).

Input schema (one row = one contract/announcement at the pre-registered horizon)
------------------------------------------------------------------------------
required
  contract_id   str    unique row key
  cluster_id    str    inference cluster (arm D: event; arm T: stock)
  family_id     str    unit on which `treated` and `marginal` are frozen
                       (arm D: contract series/category; arm T: stock)
  treated       0/1    exposed to the shock (frozen list, pre-treatment)
  post          0/1    resolves after the shock date
  marginal      0/1    pre-registered marginal stratum (frozen list, pre-treatment)
  rel_period    int    event-time bin; < 0 pre, >= 0 post (must agree with `post`)
  y             float  resolved value (arm D: payoff in {0,1};
                       arm T: log price after resolution, benchmark-adjusted)
  q             float  price at the fixed horizon before resolution
                       (arm D: in [0,1]; arm T: log price, benchmark-adjusted)
  participation float  log count of distinct active informed-side participants
                       (pre-registered proxy; see prereg section on the exit check)
arm D additionally
  f             float  public forecast probability in [0,1], time-stamped no later
                       than the price snapshot
arm T additionally
  half_spread   float  quoted half-spread at the snapshot (first-stage variable)
  scale         float  > 0, pre-period volatility used to normalise the loss
optional
  half_spread (arm D, for D_M and the spread outcome), scale (arm D, default 1),
  horizon_hours, snapshot_ts, resolve_ts (ISO 8601), volume_usd

Loss              L = ((y - q) / scale)^2, optionally capped at --loss-cap.
Estimand          tau_M = difference-in-differences of the mean outcome in the
                  marginal stratum, saturated cells, CR1 cluster-robust by cluster_id.
Primary outcome   arm T: L.
                  arm D: S = q(1-q), the error a calibrated price carries (Brier
                  identity (y-q)^2 = q(1-q) + (y-q)(1-2q), chapter 8). S has no
                  outcome noise, which is what makes arm D feasible; it is valid
                  only if the second term has no differential change, so a
                  calibration gate (G0d) must pass and the model-free estimate on
                  L must agree in direction. `--primary L` forces the model-free
                  outcome in arm D.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import sys
import tempfile

import numpy as np
from scipy.special import ndtr, stdtr, stdtrit

__version__ = "1.0.0"

# ----------------------------------------------------------------------------
# Pre-registered constants (changing any of them is a deviation; see prereg).
# ----------------------------------------------------------------------------
ALPHA = 0.025            # one-sided level of every confirmatory test
SESOI_FRAC = 0.10        # smallest effect of interest, share of baseline loss
EXIT_MIN = 0.10          # log points; smaller participation drops count as "no exit"
MIN_CLUSTERS = 30        # per marginal-stratum cell
PLACEBO_P = 0.05         # two-sided; placebo must NOT reject
COST_FLOOR = 0.0005      # floor of the half-spread cost proxy in D_M (chapter 8)

# cell code = 4*marginal + 2*treated + post
W_M = np.array([0, 0, 0, 0, 1, -1, -1, 1], dtype=float)   # DiD, marginal stratum
W_N = np.array([1, -1, -1, 1, 0, 0, 0, 0], dtype=float)   # DiD, non-marginal
BASE_CELL = 4                                             # marginal, control, pre


# ----------------------------------------------------------------------------
# Estimation core (numpy only; shared with power_sim.py)
# ----------------------------------------------------------------------------
def cluster_index(ids) -> tuple[np.ndarray, int]:
    """Map arbitrary cluster labels to 0..G-1."""
    _, idx = np.unique(np.asarray(ids), return_inverse=True)
    return idx.astype(np.int64), int(idx.max()) + 1 if idx.size else 0


def sat_fit(out, cell, cl, n_cl):
    """Saturated 8-cell regression with Liang-Zeger CR1 covariance.

    OLS on eight cell dummies has the cell means as coefficients. The sandwich is
    V = D^-1 (S'S) D^-1 * G/(G-1), D = diag(n_cell), S[g, c] = sum of residuals of
    cluster g in cell c. Clusters may span cells (arm T) or be nested (arm D).
    Returns (means, V, n_cell, present) with present[g, c] = cluster g has rows in c.
    """
    ok = np.isfinite(out)
    if not ok.all():
        out, cell, cl = out[ok], cell[ok], cl[ok]
    n_c = np.bincount(cell, minlength=8).astype(float)
    with np.errstate(invalid="ignore", divide="ignore"):
        mean = np.bincount(cell, weights=out, minlength=8) / n_c
    key = cl * 8 + cell
    resid = out - mean[cell]
    S = np.bincount(key, weights=resid, minlength=n_cl * 8).reshape(n_cl, 8)
    present = np.bincount(key, minlength=n_cl * 8).reshape(n_cl, 8) > 0
    G = int(present.any(axis=1).sum())
    with np.errstate(invalid="ignore", divide="ignore"):
        V = (S.T @ S) / np.outer(n_c, n_c) * (G / max(G - 1, 1))
    return mean, V, n_c, present


def contrast(fit, w, alpha=ALPHA):
    """Linear contrast of cell means with CR1 SE and t reference distribution.

    df = (clusters contributing to the contrast) - (cells in the contrast).
    """
    mean, V, n_c, present = fit
    used = w != 0
    if (n_c[used] == 0).any():
        return dict(est=math.nan, se=math.nan, t=math.nan, df=0, p_pos=math.nan,
                    p_neg=math.nan, p_two=math.nan, lo=math.nan, hi=math.nan)
    est = float(w[used] @ mean[used])
    se = float(math.sqrt(max(w[used] @ V[np.ix_(used, used)] @ w[used], 0.0)))
    df = int(present[:, used].any(axis=1).sum()) - int(used.sum())
    if se <= 0 or df < 1:
        return dict(est=est, se=se, t=math.nan, df=df, p_pos=math.nan,
                    p_neg=math.nan, p_two=math.nan, lo=math.nan, hi=math.nan)
    t = est / se
    p_neg = float(stdtr(df, t))          # H1: contrast < 0
    p_pos = 1.0 - p_neg                  # H1: contrast > 0
    crit = float(stdtrit(df, 1.0 - alpha))
    return dict(est=est, se=se, t=t, df=df, p_pos=p_pos, p_neg=p_neg,
                p_two=2.0 * min(p_pos, p_neg), lo=est - crit * se, hi=est + crit * se)


def loss(a, loss_cap=None):
    scale = a.get("scale")
    e = a["y"] - a["q"]
    L = (e / scale) ** 2 if scale is not None else e ** 2
    return np.minimum(L, loss_cap) if loss_cap else L


def analyze(a, arm="D", alpha=ALPHA, sesoi_frac=SESOI_FRAC, exit_min=EXIT_MIN,
            min_clusters=MIN_CLUSTERS, placebo_p=PLACEBO_P, loss_cap=None, primary=None):
    """Run the pre-registered estimators and the decision rule on a dict of arrays.

    Keys of `a`: y, q, treated, post, marginal, rel_period, cl (0..n_cl-1), n_cl,
    participation; f (arm D); half_spread, scale (arm T; optional in arm D).
    """
    cell = (4 * a["marginal"] + 2 * a["treated"] + a["post"]).astype(np.int64)
    cl, n_cl = a["cl"], a["n_cl"]
    L = loss(a, loss_cap)

    primary = primary or ("S" if arm == "D" else "L")
    if primary == "S" and arm != "D":
        raise ValueError("primary outcome S is defined for arm D only")
    fitL = sat_fit(L, cell, cl, n_cl)
    res = {"tau_M_L": contrast(fitL, W_M, alpha)}       # model-free
    base_L = float(fitL[0][BASE_CELL])
    if arm == "D":
        S = a["q"] * (1.0 - a["q"])
        fitS = sat_fit(S, cell, cl, n_cl)
        res["tau_M_S"] = contrast(fitS, W_M, alpha)     # calibration-assisted
        # Brier-identity remainder; its DiD is zero if calibration does not change
        res["calib_M"] = contrast(sat_fit(L - S, cell, cl, n_cl), W_M, alpha)
    fitP = fitS if primary == "S" else fitL
    res["tau_M"] = res["tau_M_S"] if primary == "S" else res["tau_M_L"]   # PRIMARY
    res["tau_N"] = contrast(fitP, W_N, alpha)
    res["tau_M_minus_N"] = contrast(fitP, W_M - W_N, alpha)
    base = float(fitP[0][BASE_CELL])
    sesoi = sesoi_frac * base

    # First stage: did the shock do what it was supposed to do?
    # Arm D: the public forecast must get SHARPER, f(1-f) falls (the model-free
    # public loss (y-f)^2 is reported next to it). Arm T: half-spread must RISE.
    if arm == "D":
        fs_var, fs_sign = a["f"] * (1.0 - a["f"]), -1
    else:
        fs_var, fs_sign = a["half_spread"], +1
    fitF = sat_fit(fs_var, cell, cl, n_cl)
    n_c = fitF[2]
    wm = n_c[7] / (n_c[7] + n_c[3]) if (n_c[7] + n_c[3]) > 0 else math.nan
    res["first_stage"] = contrast(fitF, wm * W_M + (1.0 - wm) * W_N, alpha)
    if arm == "D":
        res["first_stage_brier"] = contrast(
            sat_fit((a["y"] - a["f"]) ** 2, cell, cl, n_cl), wm * W_M + (1.0 - wm) * W_N, alpha)
    fs_p = res["first_stage"]["p_neg"] if fs_sign < 0 else res["first_stage"]["p_pos"]

    # Exit check: participation in the marginal stratum (predicted to fall).
    res["exit_M"] = contrast(sat_fit(a["participation"], cell, cl, n_cl), W_M, alpha)

    # Secondary outcomes.
    if arm == "D":
        V = (a["y"] - a["f"]) ** 2 - L           # value of the price over the forecast
        res["info_value_M"] = contrast(sat_fit(V, cell, cl, n_cl), W_M, alpha)
    if a.get("half_spread") is not None:
        res["spread_M"] = contrast(sat_fit(a["half_spread"], cell, cl, n_cl), W_M, alpha)

    # Placebo: same estimator on pre-period rows, fake shock at the pre-period midpoint.
    pre = a["post"] == 0
    periods = np.unique(a["rel_period"][pre])
    if periods.size >= 2:
        cut = periods[periods.size // 2]
        fake = (a["rel_period"][pre] >= cut).astype(np.int64)
        pcell = 4 * a["marginal"][pre] + 2 * a["treated"][pre] + fake
        P_out = S if primary == "S" else L
        res["placebo_M"] = contrast(sat_fit(P_out[pre], pcell.astype(np.int64), cl[pre], n_cl),
                                    W_M, alpha)
        placebo_ok = bool(res["placebo_M"]["p_two"] >= placebo_p)
    else:
        res["placebo_M"] = None
        placebo_ok = False

    # Gates.
    present = fitL[3]
    g_cells = {int(c): int(present[:, c].sum()) for c in (4, 5, 6, 7)}
    gates = {
        "G0a_first_stage": bool(fs_p < alpha),
        "G0b_placebo": placebo_ok,
        "G0c_min_clusters": bool(min(g_cells.values()) >= min_clusters),
    }
    if primary == "S":
        gates["G0d_calibration"] = bool(res["calib_M"]["p_two"] >= placebo_p)
    design_ok = all(gates.values())
    tm, ex = res["tau_M"], res["exit_M"]
    confirm = bool(tm["p_pos"] < alpha)          # nan compares False
    refute = bool(tm["hi"] < sesoi)
    # with the calibration-assisted outcome the model-free estimate must agree
    agree_c = primary == "L" or res["tau_M_L"]["est"] > 0
    agree_r = primary == "L" or res["tau_M_L"]["est"] < sesoi_frac * base_L

    if not design_ok:
        verdict, sub = "UNINFORMATIVE", "design gate failed: " + ",".join(
            k for k, v in gates.items() if not v)
    elif (confirm and not agree_c) or (refute and not confirm and not agree_r):
        verdict, sub = "INCONCLUSIVE", "calibration-assisted and model-free estimates disagree"
    elif confirm:
        verdict = "CONFIRMED"
        sub = "exit observed" if ex["p_neg"] < alpha else "exit not established"
    elif refute:
        verdict = "REFUTED"
        if ex["p_neg"] < alpha:
            sub = "R-A: exit occurred, error did not rise"
        elif ex["lo"] > -exit_min:
            sub = "R-B: no exit beyond the trivial bound"
        else:
            sub = "R-C: error did not rise, exit unresolved"
    else:
        verdict, sub = "INCONCLUSIVE", "neither tau_M > 0 nor tau_M < SESOI established"

    return dict(estimates=res, primary=primary, baseline_loss=base, sesoi=sesoi, gates=gates,
                clusters_marginal_cells=g_cells, verdict=verdict, sub=sub,
                primary_reject=confirm, refute_bound=refute)


# ----------------------------------------------------------------------------
# Synthetic data generator (arm D). Used by --selftest and by power_sim.py.
# ----------------------------------------------------------------------------
DGP_DEFAULTS = dict(
    v_pub=0.50, v_priv=0.25, v_res=0.25,   # variance shares of the latent outcome
    d_priv=0.05, d_res=0.05,               # shares the shock moves into v_pub
    shock=True,                            # False: sharp null, nothing changes
    mean_markets=8.0,                      # contracts per event (ladder of strikes)
    strike_sd_treated=1.0, strike_sd_control=1.3,
    share_treated=0.5, share_post=0.5, share_marginal=1 / 3,
    price_noise=0.01, tick=0.01,
    post_noise=0.0,                        # common additive price noise after the date
    trend_viol=0.0,                        # differential pre-trend (design violation)
    n_pre=4, n_post=4,
)


def simulate_event_contracts(n_events, pi_exit, rng, **over):
    """Synthetic binary event contracts with endogenous informed exit.

    Latent x = u_pub + u_priv + u_res per event; contract j pays 1{x > k_j}.
    Public forecast f = P(y=1 | u_pub). If informed traders are present the price
    is P(y=1 | u_pub, u_priv), otherwise it is f. Both are calibrated. The shock
    raises v_pub in treated post-period events. Under the theory, informed traders
    in marginal treated post-period events exit with probability pi_exit.
    pi_exit = 0 is the standard benchmark (more public information, lower error).
    """
    p = {**DGP_DEFAULTS, **over}
    G = int(n_events)

    def split(share):
        z = np.zeros(G, dtype=np.int64)
        z[: int(round(share * G))] = 1
        return rng.permutation(z)

    T, P, M = split(p["share_treated"]), split(p["share_post"]), split(p["share_marginal"])
    rel = np.where(P == 1, rng.integers(0, p["n_post"], G), rng.integers(-p["n_pre"], 0, G))

    shocked = (T == 1) & (P == 1) & bool(p["shock"])
    v_priv = np.where(shocked, p["v_priv"] - p["d_priv"], p["v_priv"])
    v_res = np.where(shocked, p["v_res"] - p["d_res"], p["v_res"])
    v_pub = 1.0 - v_priv - v_res

    exit_ = (T == 1) & (P == 1) & (M == 1) & (rng.random(G) < pi_exit)
    informed = ~exit_

    u_pub = rng.normal(0, 1, G) * np.sqrt(v_pub)
    u_priv = rng.normal(0, 1, G) * np.sqrt(v_priv)
    x = u_pub + u_priv + rng.normal(0, 1, G) * np.sqrt(v_res)

    m = 1 + rng.poisson(rng.gamma(2.0, (p["mean_markets"] - 1.0) / 2.0, G))
    ev = np.repeat(np.arange(G), m)
    n = ev.size
    k = rng.normal(0, 1, n) * np.where(T[ev] == 1, p["strike_sd_treated"], p["strike_sd_control"])

    y = (x[ev] > k).astype(float)
    f = ndtr((u_pub[ev] - k) / np.sqrt(v_priv[ev] + v_res[ev]))
    q_inf = ndtr((u_pub[ev] + u_priv[ev] - k) / np.sqrt(v_res[ev]))
    q = np.where(informed[ev], q_inf, f)

    sd = np.full(n, p["price_noise"])
    sd = np.sqrt(sd ** 2 + (p["post_noise"] * P[ev]) ** 2)
    if p["trend_viol"]:
        drift = p["trend_viol"] * (rel[ev] + p["n_pre"]) * ((T[ev] == 1) & (M[ev] == 1))
        sd = np.sqrt(sd ** 2 + drift ** 2)
    q = q + rng.normal(0, 1, n) * sd
    q = np.clip(np.round(q / p["tick"]) * p["tick"], 0.005, 0.995)
    f = np.clip(f, 0.001, 0.999)

    part = 3.0 + 0.8 * informed + 0.3 * (1 - M) + rng.normal(0, 0.5, G)
    hs = 0.005 + 0.02 * np.sqrt(q * (1 - q)) * np.where(informed[ev], 1.0, 1.5) \
        + np.abs(rng.normal(0, 0.002, n))

    return dict(y=y, q=q, f=f, treated=T[ev], post=P[ev], marginal=M[ev],
                rel_period=rel[ev], cl=ev, n_cl=G, participation=part[ev],
                half_spread=hs, scale=None)


# ----------------------------------------------------------------------------
# I/O, validation, reporting (pandas layer)
# ----------------------------------------------------------------------------
REQUIRED = ["contract_id", "cluster_id", "family_id", "treated", "post", "marginal",
            "rel_period", "y", "q", "participation"]
REQUIRED_ARM = {"D": ["f"], "T": ["half_spread", "scale"]}


class SchemaError(ValueError):
    pass


def read_table(path):
    import pandas as pd
    ext = os.path.splitext(path)[1].lower()
    if ext in (".parquet", ".pq"):
        return pd.read_parquet(path)
    if ext in (".csv", ".gz", ".txt"):
        return pd.read_csv(path, dtype={"contract_id": str, "cluster_id": str, "family_id": str})
    raise SchemaError(f"unsupported file type: {ext} (use .csv or .parquet)")


def validate(df, arm):
    """Raise SchemaError listing every violation. No row is silently dropped."""
    errs = []
    need = REQUIRED + REQUIRED_ARM[arm]
    missing = [c for c in need if c not in df.columns]
    if missing:
        raise SchemaError("missing columns: " + ", ".join(missing))
    if len(df) == 0:
        raise SchemaError("no rows")
    if df["contract_id"].duplicated().any():
        errs.append("contract_id is not unique")
    for c in need:
        if df[c].isna().any():
            errs.append(f"{c}: {int(df[c].isna().sum())} missing values")
    for c in ("treated", "post", "marginal"):
        if not df[c].isin([0, 1]).all():
            errs.append(f"{c}: values outside {{0,1}}")
    if not ((df["rel_period"] >= 0).astype(int) == df["post"]).all():
        errs.append("post disagrees with rel_period (post must equal rel_period >= 0)")
    for c in ("treated", "marginal"):
        if (df.groupby("family_id")[c].nunique() > 1).any():
            errs.append(f"{c} varies within family_id (lists must be frozen pre-treatment)")
    if arm == "D":
        if not df["y"].isin([0, 1]).all():
            errs.append("arm D: y must be 0 or 1")
        for c in ("q", "f"):
            if not df[c].between(0, 1).all():
                errs.append(f"arm D: {c} outside [0,1]")
        if (df.groupby("cluster_id")[["treated", "post", "marginal"]].nunique() > 1).any().any():
            errs.append("arm D: an event (cluster_id) spans more than one design cell")
    if arm == "T" and not (df["scale"] > 0).all():
        errs.append("arm T: scale must be > 0")
    if "half_spread" in df.columns and (df["half_spread"] < 0).any():
        errs.append("half_spread < 0")
    if "horizon_hours" in df.columns and df["horizon_hours"].nunique() > 1:
        errs.append("horizon_hours is not constant (one pre-registered horizon per run)")
    if {"snapshot_ts", "resolve_ts"} <= set(df.columns):
        import pandas as pd
        if (pd.to_datetime(df["snapshot_ts"], utc=True) >= pd.to_datetime(df["resolve_ts"], utc=True)).any():
            errs.append("snapshot_ts not strictly before resolve_ts (look-ahead)")
    if errs:
        raise SchemaError("; ".join(errs))


def to_arrays(df):
    cl, n_cl = cluster_index(df["cluster_id"].to_numpy())
    g = lambda c: df[c].to_numpy(dtype=float) if c in df.columns else None
    return dict(y=g("y"), q=g("q"), f=g("f"), scale=g("scale"), half_spread=g("half_spread"),
                participation=g("participation"),
                treated=df["treated"].to_numpy(dtype=np.int64),
                post=df["post"].to_numpy(dtype=np.int64),
                marginal=df["marginal"].to_numpy(dtype=np.int64),
                rel_period=df["rel_period"].to_numpy(dtype=np.int64), cl=cl, n_cl=n_cl)


def descriptives(df, arm, loss_cap=None):
    """Cell table in the conventions of chapter 8: Brier, q(1-q), D_M, CR1 SE, DEFF."""
    rows = []
    d = df.copy()
    scale = d["scale"] if "scale" in d.columns else 1.0
    d["_L"] = ((d["y"] - d["q"]) / scale) ** 2
    if loss_cap:
        d["_L"] = d["_L"].clip(upper=loss_cap)
    has_c = "half_spread" in d.columns
    if has_c:
        d["_dm"] = d["_L"] - 2.0 * d["half_spread"].clip(lower=COST_FLOOR)
    for (mg, tr, po), s in d.groupby(["marginal", "treated", "post"]):
        n, G = len(s), s["cluster_id"].nunique()
        dev = s["_L"] - s["_L"].mean()
        cs = dev.groupby(s["cluster_id"]).sum()
        var_cl = float((cs ** 2).sum()) / n ** 2 * (G / (G - 1)) if G > 1 else math.nan
        var_iid = float(dev.var(ddof=1)) / n if n > 1 else math.nan
        row = dict(marginal=int(mg), treated=int(tr), post=int(po), n=n, G=G,
                   mean_loss=float(s["_L"].mean()), se_cr1=math.sqrt(var_cl) if var_cl == var_cl else math.nan,
                   deff=var_cl / var_iid if var_iid and var_iid > 0 else math.nan)
        if arm == "D":
            row["mean_q1q"] = float((s["q"] * (1 - s["q"])).mean())
            row["public_loss"] = float(((s["y"] - s["f"]) ** 2).mean())
        if has_c:
            row["D_M"] = float(s["_dm"].mean())
        rows.append(row)
    return rows


def robustness(df, arm, loss_cap=None, primary="L"):
    """Pre-registered robustness on the primary outcome: equal weight per cluster and
    cell; leave-one-family-out range and sign changes."""
    out = {}
    d = df.copy()
    scale = d["scale"] if "scale" in d.columns else 1.0
    d["_L"] = ((d["y"] - d["q"]) / scale) ** 2
    if loss_cap:
        d["_L"] = d["_L"].clip(upper=loss_cap)
    if primary == "S":
        d["_L"] = d["q"] * (1.0 - d["q"])
    # (i) one observation per cluster x cell (equal weight per event / stock-period)
    ev = d.groupby(["cluster_id", "marginal", "treated", "post"], as_index=False)["_L"].mean()
    cl, n_cl = cluster_index(ev["cluster_id"].to_numpy())
    cell = (4 * ev["marginal"] + 2 * ev["treated"] + ev["post"]).to_numpy(dtype=np.int64)
    out["tau_M_equal_weight"] = contrast(sat_fit(ev["_L"].to_numpy(float), cell, cl, n_cl), W_M)
    # (ii) leave one family out
    fams = d.loc[d["marginal"] == 1, "family_id"].unique()
    if 2 <= len(fams) <= 2000:
        cl, n_cl = cluster_index(d["cluster_id"].to_numpy())
        cell = (4 * d["marginal"] + 2 * d["treated"] + d["post"]).to_numpy(dtype=np.int64)
        Lv, fam = d["_L"].to_numpy(float), d["family_id"].to_numpy()
        full = contrast(sat_fit(Lv, cell, cl, n_cl), W_M)["est"]
        ests = []
        for fm in fams:
            keep = fam != fm
            ests.append(contrast(sat_fit(Lv[keep], cell[keep], cl[keep], n_cl), W_M)["est"])
        ests = np.array(ests, dtype=float)
        ests = ests[np.isfinite(ests)]
        out["leave_one_family_out"] = dict(
            n_families=int(len(fams)), min=float(ests.min()), max=float(ests.max()),
            sign_changes=int((np.sign(ests) != np.sign(full)).sum()))
    else:
        out["leave_one_family_out"] = dict(n_families=int(len(fams)), skipped=True)
    return out


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run(df, arm, loss_cap=None, primary=None):
    validate(df, arm)
    res = analyze(to_arrays(df), arm=arm, loss_cap=loss_cap, primary=primary)
    res["descriptives"] = descriptives(df, arm, loss_cap)
    res["robustness"] = robustness(df, arm, loss_cap, res["primary"])
    res["config"] = dict(arm=arm, alpha_one_sided=ALPHA, sesoi_frac=SESOI_FRAC,
                         exit_min=EXIT_MIN, min_clusters=MIN_CLUSTERS, placebo_p=PLACEBO_P,
                         loss_cap=loss_cap, n_rows=int(len(df)),
                         n_clusters=int(df["cluster_id"].nunique()), version=__version__)
    return res


def fmt(res):
    e = res["estimates"]
    lines = []
    lines.append(f"rows {res['config']['n_rows']}, clusters {res['config']['n_clusters']}, "
                 f"arm {res['config']['arm']}, primary outcome {res['primary']}, one-sided alpha {ALPHA}")
    lines.append(f"baseline of primary outcome (marginal, control, pre) {res['baseline_loss']:.5f}   "
                 f"SESOI {res['sesoi']:.5f}")
    lines.append(f"{'estimand':<18}{'est':>10}{'CR1 se':>10}{'t':>8}{'df':>6}"
                 f"{'p(>0)':>9}{'p(<0)':>9}{'CI lo':>10}{'CI hi':>10}")
    for k, v in e.items():
        if v is None:
            lines.append(f"{k:<18}  not estimable")
            continue
        lines.append(f"{k:<18}{v['est']:>+10.5f}{v['se']:>10.5f}{v['t']:>+8.2f}{v['df']:>6d}"
                     f"{v['p_pos']:>9.4f}{v['p_neg']:>9.4f}{v['lo']:>+10.5f}{v['hi']:>+10.5f}")
    lines.append("gates: " + "  ".join(f"{k}={'pass' if v else 'FAIL'}" for k, v in res["gates"].items())
                 + f"   clusters in marginal cells {res['clusters_marginal_cells']}")
    lines.append(f"VERDICT: {res['verdict']} ({res['sub']})")
    return "\n".join(lines)


# ----------------------------------------------------------------------------
# Self-test on synthetic data
# ----------------------------------------------------------------------------
def arrays_to_frame(a, n_families=60):
    import pandas as pd
    n = a["y"].size
    # a family is a (treated, marginal) x series bucket, so both flags are frozen in it
    series = a["cl"] % n_families
    fam = [f"T{t}M{m}_S{s:03d}" for t, m, s in zip(a["treated"], a["marginal"], series)]
    return pd.DataFrame(dict(
        contract_id=[f"SYN-{i:07d}" for i in range(n)],
        cluster_id=[f"EV-{c:06d}" for c in a["cl"]],
        family_id=fam, treated=a["treated"], post=a["post"], marginal=a["marginal"],
        rel_period=a["rel_period"], y=a["y"], q=a["q"], f=a["f"],
        participation=a["participation"], half_spread=a["half_spread"],
        horizon_hours=24.0))


def brute_cr1(out, X, cl):
    """Textbook CR1 sandwich, for checking sat_fit."""
    XtXi = np.linalg.inv(X.T @ X)
    beta = XtXi @ X.T @ out
    u = out - X @ beta
    G = np.unique(cl).size
    meat = np.zeros((X.shape[1], X.shape[1]))
    for g in np.unique(cl):
        s = X[cl == g].T @ u[cl == g]
        meat += np.outer(s, s)
    return beta, XtXi @ meat @ XtXi * G / (G - 1)


def selftest():
    print("=" * 78)
    print("SELFTEST ON SYNTHETIC DATA GENERATED INSIDE THIS SCRIPT -- NOT EMPIRICAL RESULTS")
    print("=" * 78)
    checks = []

    def check(name, cond, detail=""):
        checks.append(bool(cond))
        print(f"[{'ok' if cond else 'FAIL'}] {name}" + (f"  {detail}" if detail else ""))

    # 1. sat_fit equals the textbook CR1 sandwich
    rng = np.random.default_rng(20261223)
    a = simulate_event_contracts(300, 0.6, rng)
    cell = (4 * a["marginal"] + 2 * a["treated"] + a["post"]).astype(np.int64)
    L = loss(a)
    mean, V, _, _ = sat_fit(L, cell, a["cl"], a["n_cl"])
    X = (cell[:, None] == np.arange(8)[None, :]).astype(float)
    b2, V2 = brute_cr1(L, X, a["cl"])
    check("cell-mean OLS matches brute-force OLS", np.allclose(mean, b2, atol=1e-10))
    check("CR1 covariance matches brute-force sandwich", np.allclose(V, V2, atol=1e-12),
          f"max abs diff {np.abs(V - V2).max():.2e}")

    # 2. the estimator recovers the known effect of the generator (large sample).
    # The assertions are on quantities that sit many standard errors from their
    # threshold at this sample size. The verdict itself is printed but asserted only
    # loosely, because the placebo and calibration gates each fail by chance in about
    # 5% of valid designs at any sample size.
    N_EV = 24000
    with tempfile.TemporaryDirectory() as tmp:
        scen = [("theory, exit share 0.8", dict(pi_exit=0.8), "REFUTED"),
                ("standard benchmark, no exit", dict(pi_exit=0.0), "CONFIRMED"),
                ("sharp null, no shock", dict(pi_exit=0.0, shock=False), "CONFIRMED")]
        for i, (name, kw, expect) in enumerate(scen):
            rng = np.random.default_rng(1000 + i)
            pi = kw.pop("pi_exit")
            arr = simulate_event_contracts(N_EV, pi, rng, **kw)
            df = arrays_to_frame(arr)
            path = os.path.join(tmp, f"synthetic_{i}.csv")
            df.to_csv(path, index=False)
            res = run(read_table(path), "D")
            print(f"\n--- synthetic scenario: {name} ({N_EV} events, {len(df)} contracts) ---")
            print(fmt(res))
            check(f"verdict is not {expect}", res["verdict"] != expect, res["verdict"])
            if i == 0:
                res0, df0, path0 = res, df, path
                check("primary test rejects under the theory DGP", res["primary_reject"])
                check("exit detected under the theory DGP", res["estimates"]["exit_M"]["p_neg"] < ALPHA)
                check("price information value falls under exit",
                      res["estimates"]["info_value_M"]["est"] < 0)
                # CSV and Parquet give the same numbers
                try:
                    pq = os.path.join(tmp, "synthetic_0.parquet")
                    df.to_parquet(pq, index=False)
                    r2 = run(read_table(pq), "D")
                    check("Parquet round trip reproduces the CSV estimate",
                          abs(r2["estimates"]["tau_M"]["est"] - res["estimates"]["tau_M"]["est"]) < 1e-9)
                except ImportError:
                    print("[skip] Parquet round trip (pyarrow not installed)")
                check("input hash is stable", sha256_file(path) == sha256_file(path))
            if i == 1:
                check("tau_M < 0 under the standard benchmark", res["estimates"]["tau_M"]["est"] < 0)
                check("refutation bound holds under the standard benchmark", res["refute_bound"])
                check("first stage: public forecast sharpens",
                      res["estimates"]["first_stage"]["est"] < 0)
            if i == 2:
                check("tau_M within 4 SE of zero under the sharp null",
                      abs(res["estimates"]["tau_M"]["t"]) < 4)
                check("first stage within 4 SE of zero under the sharp null",
                      abs(res["estimates"]["first_stage"]["t"]) < 4)

        # 3. validation refuses bad input
        print()
        bad_cases = {
            "price outside [0,1]": lambda d: d.assign(q=d["q"].where(d.index != 3, 1.2)),
            "non-binary payoff": lambda d: d.assign(y=d["y"].where(d.index != 5, 0.5)),
            "post disagrees with rel_period": lambda d: d.assign(post=1 - d["post"]),
            "duplicate contract_id": lambda d: d.assign(contract_id="X"),
            "missing column f": lambda d: d.drop(columns=["f"]),
            "missing value in q": lambda d: d.assign(q=d["q"].where(d.index != 7)),
            "marginal not frozen in family": lambda d: d.assign(
                marginal=d["marginal"].where(d.index != 0, 1 - d["marginal"].iloc[0])),
            "mixed horizons": lambda d: d.assign(
                horizon_hours=d["horizon_hours"].where(d.index != 0, 168.0)),
        }
        for name, mut in bad_cases.items():
            try:
                validate(mut(df0.copy()), "D")
                check(f"validation rejects: {name}", False, "accepted")
            except SchemaError as ex:
                check(f"validation rejects: {name}", True)

        # 4. arm T path (continuous outcome, clusters spanning periods)
        rng = np.random.default_rng(77)
        nS, nQ = 900, 8
        st = np.repeat(np.arange(nS), nQ)
        relp = np.tile(np.arange(-4, 4), nS)
        Ts, Ms = rng.permutation(nS) < nS // 2, rng.permutation(nS) < nS // 3
        sig = np.exp(rng.normal(-3, 0.3, nS))
        hit = Ts[st] & Ms[st] & (relp >= 0)
        r = rng.standard_t(5, st.size) / math.sqrt(5 / 3) * sig[st] * np.sqrt(1 + 1.0 * hit)
        import pandas as pd
        dT = pd.DataFrame(dict(
            contract_id=[f"SYN-T-{i}" for i in range(st.size)],
            cluster_id=[f"STK-{s}" for s in st], family_id=[f"STK-{s}" for s in st],
            treated=Ts[st].astype(int), post=(relp >= 0).astype(int), marginal=Ms[st].astype(int),
            rel_period=relp, y=r, q=0.0, scale=sig[st],
            participation=3 - 0.5 * hit + rng.normal(0, 0.3, st.size),
            half_spread=0.01 + 0.02 * (Ts[st] & (relp >= 0)) + np.abs(rng.normal(0, 0.003, st.size))))
        resT = run(dT, "T", loss_cap=25.0)
        print("\n--- synthetic scenario: arm T, announcement variance doubled in the marginal stratum ---")
        print(fmt(resT))
        check("arm T: verdict is CONFIRMED", resT["verdict"] == "CONFIRMED", resT["verdict"])
        check("arm T: tau_M near the generator's value (+1 before the cap)",
              0.5 < resT["estimates"]["tau_M"]["est"] < 1.3)

    print("\n" + "=" * 78)
    print(f"SELFTEST {'PASSED' if all(checks) else 'FAILED'}: {sum(checks)}/{len(checks)} checks ok "
          "(synthetic data only)")
    print("=" * 78)
    return 0 if all(checks) else 1


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--input", help="CSV or Parquet file following the documented schema")
    ap.add_argument("--arm", choices=["D", "T"], default="D",
                    help="D: disclosure shock, binary contracts. T: tick/latency shock.")
    ap.add_argument("--out", default="results.json", help="where to write the results JSON")
    ap.add_argument("--loss-cap", type=float, default=None,
                    help="cap on the normalised loss (pre-registered: none in arm D, 25 in arm T)")
    ap.add_argument("--primary", choices=["L", "S"], default=None,
                    help="primary outcome; default S in arm D, L in arm T (pre-registered)")
    ap.add_argument("--selftest", action="store_true", help="run on synthetic data and exit")
    args = ap.parse_args(argv)

    if args.selftest:
        return selftest()
    if not args.input:
        ap.error("--input is required unless --selftest is given")
    try:
        df = read_table(args.input)
        res = run(df, args.arm, args.loss_cap, args.primary)
    except SchemaError as ex:
        print(f"SCHEMA ERROR: {ex}", file=sys.stderr)
        return 2
    res["config"]["input"] = os.path.basename(args.input)
    res["config"]["input_sha256"] = sha256_file(args.input)
    print(fmt(res))
    with open(args.out, "w") as fh:
        json.dump(res, fh, indent=2, default=float)
    print(f"results written to {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
