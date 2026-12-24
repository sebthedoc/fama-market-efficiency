import sys
if sys.flags.optimize:
    sys.exit("run without python -O: the tests are assert statements")
import json, re
import numpy as np
J = json.load(open("armT_sim_raw.json"))
C, M = J["cells"], J["mde"]
S3 = [1200, 1800, 2400]
SHARE = {2400: "100\\%", 1800: "75\\%", 1200: "50\\%"}

def cell(key, S, k=0.0, c=0.0, **ex):
    r = [x for x in C if x["key"] == key and x["stocks"] == S and x["kappa"] == k and x["c"] == c
         and (not ex or x["extra"] == ex)]
    assert len(r) == 1, (key, S, k, c, ex, len(r))
    return r[0]

def mde(S, c, al, rule, tg):
    return [m for m in M if (m["stocks"], m["c"], m["alpha"], m["rule"], m["target"]) == (S, c, al, rule, tg)][0]

for m in M:  # add the contrast at the MDE
    if m["mde"] is not None:
        sub = sorted([x for x in C if x["key"] == "power" and x["stocks"] == m["stocks"] and x["c"] == m["c"]], key=lambda x: x["kappa"])
        m["diff"] = float(np.interp(m["mde"], [x["kappa"] for x in sub], [x["diff"] for x in sub]))

def cols(S, c, al, rule, tau="tau_M"):
    out = []
    for tg in (0.8, 0.9):
        m = mde(S, c, al, rule, tg)
        out += ["n/r", "", ""] if m["mde"] is None else [f"{m['mde']:.3f}", f"${m[tau]:+.3f}$", f"{m['achieved']:.3f}"]
    return out

def num(S): return f"{S:,}".replace(",", "{,}")

# ---- LaTeX: full power table (arm D rows copied from w182 v2, arm T replaced)
src = open("../w182-prereg-power-recompute/prereg_power_v2.md").read()
drows = [l for l in src.splitlines() if l.startswith("D, $") and l.endswith("\\\\")]
assert len(drows) == 7, len(drows)

trows = []
for al, lab in ((0.025, "0.025"), (0.0125, "0.0125")):
    for S in S3:
        t0 = cell("power", S)["tau_M"]
        trows.append(" & ".join([f"T, IUT, $\\alpha={lab}$", num(S), f"${t0:+.4f}$", "n/a"] + cols(S, 0.0, al, "iut")) + " \\\\")

T1 = r"""\begin{table}[!htbp]
\centering
\caption{Simulated minimum detectable effect of the primary test. Arm~D: one-sided $\alpha=0.025$, sole insider leaving one third of the private variance unrevealed (Theorem~DR6 cap). Arm~T: intersection-union test, $p_{+,T}=\max\{p_+(\tau_M),\,p_+(\tau_M-\tau_{N,\mathrm{bind}})\}<\alpha$, at $\alpha=0.025$ and at the first Holm step $0.0125$; the clusters are binding-spread stocks, one third in $M$ and two thirds in $N_{\mathrm{bind}}$, with no intensive-margin effect. $\tau(0)$ is the effect under the no-exit benchmark. MDE is the exit share $\pi$ (arm~D) or the excess variance rise $\kappa$ (arm~T); ``ach.'' is the power in fresh replications at that value. Power refers to the primary test, not to the \textsc{Confirmed} verdict. Simulated design figures, not empirical results.}
\label{pr:tab:power}
\footnotesize
\setlength{\tabcolsep}{2.4pt}
\begin{tabular}{llrrrrrrrr}
\toprule
 & & & & \multicolumn{3}{c}{80\% power} & \multicolumn{3}{c}{90\% power} \\
\cmidrule(lr){5-7}\cmidrule(lr){8-10}
Arm, outcome & Clusters & $\tau(0)$ & Break-even & MDE & $\tau_M$ & ach. & MDE & $\tau_M$ & ach. \\
\midrule
""" + "\n".join(drows) + "\n\\midrule\n" + "\n".join(trows) + r"""
\bottomrule
\end{tabular}
\end{table}"""

# ---- error rates
def trip(cells, al, f): return "/".join(f"{x[f'a{al}'][f]:.3f}".lstrip("0") for x in cells)
NULLS = [("Sharp null", "null_sharp", 0.0, 0.0, {}),
         ("Shock bites, no effect ($c=0$)", "null_boundary", 0.0, 0.0, {})] + [
         (f"Boundary: $\\tau_M=\\tau_{{N,\\mathrm{{bind}}}}>0$, $c={c:.2f}$", "null_boundary", 0.0, c, {}) for c in (0.05, 0.1, 0.2, 0.3, 0.5, 1.0)] + [
         ("Boundary: $\\tau_M=0$, $\\tau_{N,\\mathrm{bind}}<0$", "null_M_zero", 0.2, -0.2, {}),
         ("Violation: $M$ loss level $\\times1.10$, $c=0.20$", "stress_level", 0.0, 0.2, dict(m_base=1.1)),
         ("Violation: $M$ loss level $\\times1.25$, $c=0.20$", "stress_level", 0.0, 0.2, dict(m_base=1.25))]
nrows = []
for lab, key, k, c, ex in NULLS:
    cs = [cell(key, S, k, c, **ex) for S in S3]
    nrows.append(" & ".join([lab, trip(cs, 0.025, "reject_M"), trip(cs, 0.025, "reject_iut"),
                  trip(cs, 0.0125, "reject_iut"), trip(cs, 0.025, "confirmed_iut"), trip(cs, 0.025, "refuted")]) + " \\\\")
T2 = r"""\begin{table}[!htbp]
\centering
\caption{Arm~T simulated error rates for 1{,}200/1{,}800/2{,}400 binding-spread stocks (20{,}000 replications each). $c$ is a proportional rise in announcement variance common to $M$ and $N_{\mathrm{bind}}$. ``$\tau_M$ only'' is the superseded test. \textsc{Confirmed} and \textsc{Refuted} are verdict frequencies under the amended rule at $\alpha=0.025$.}
\label{pr:tab:fpr-armT}
\scriptsize
\setlength{\tabcolsep}{3pt}
\begin{tabular}{p{4.2cm}ccccc}
\toprule
 & $\tau_M$ only & \multicolumn{2}{c}{IUT rejects} & \multicolumn{2}{c}{Verdict (IUT)} \\
\cmidrule(lr){3-4}\cmidrule(lr){5-6}
Scenario & $\alpha=.025$ & $\alpha=.025$ & $\alpha=.0125$ & \textsc{Conf.} & \textsc{Ref.} \\
\midrule
""" + "\n".join(nrows) + r"""
\bottomrule
\end{tabular}
\end{table}"""

# ---- markdown tables
def md(head, rows):
    return "\n".join(["| " + " | ".join(head) + " |", "|" + "---|" * len(head)] + ["| " + " | ".join(map(str, r)) + " |" for r in rows])
H = ["Binding stocks", "α", "MDE80 κ", "τ_M", "ach.", "MDE90 κ", "τ_M", "ach."]
def block(c, rule):
    return md(H, [[S, al] + [x.replace("$", "") for x in cols(S, c, al, rule)] for al in (0.025, 0.0125) for S in S3])

def mk(S, c, al, rule, tg):
    m = mde(S, c, al, rule, tg)["mde"]
    return "n/r" if m is None else f"{m:.3f}"
cmp_rows = [[S, c, al, mk(S, c, al, "v1", .8), mk(S, c, al, "iut", .8), mk(S, c, al, "v1", .9), mk(S, c, al, "iut", .9)]
            for c in (0.0, 0.2) for al in (0.025, 0.0125) for S in S3]
curve = [[k] + [f"{cell('power', S, k, 0.0)[f'a{al}']['reject_iut']:.3f}" for al in (0.025, 0.0125) for S in S3]
         for k in (0.0, .1, .15, .2, .25, .3, .35, .4, .45, .5, .6)]
vif = [[S, f"{x['sd_M']:.4f}", f"{x['sd_diff']:.4f}", f"{x['sd_diff']/x['sd_M']:.3f}", f"{x['se_diff']/x['se_M']:.3f}",
        f"{(x['sd_diff']/x['sd_M'])**2:.2f}", f"{x['corr']:.3f}"] for S in S3 for x in [cell("null_boundary", S)]]
plain = lambda rows: [[p.strip().replace("$", "").replace("\\tau", "τ").replace("\\mathrm", "").replace("\\times", "×").replace("\\textsc", "").replace("{", "").replace("}", "").replace("\\\\", "").replace("_N,bind", "_N,bind") for p in r.split(" & ")] for r in rows]

doc = f"""# Arm T power and MDE, v2 (intersection-union comparison leg)

**All figures are simulated design figures. No market data were read.** Seed {J['seed']}; {J['reps_power']:,} replications per power cell, {J['reps_null']:,} per null cell. Estimator, gates and contrasts: unmodified `pipeline_template.py`.

**Rule tested.** p_{{+,T}} = max{{p_+(τ_M), p_+(τ_M − τ_{{N,bind}})}}, then Holm across the two arms: Arm T faces α = 0.0125 if it has the smaller p-value, and 0.025 if Arm D has already been rejected. Both levels are shown.

**Sample.** "Binding stocks" counts stocks whose pre-pilot spread is below $0.05: one third are M (bottom volume third), two thirds N_bind. 2,400 assumes all pilot stocks are binding, as v1 implicitly did; 1,800 and 1,200 are 75% and 50%. The real share is not known here.

**Effect.** Announcement variance is multiplied by 1 + c + κ in treated post-shock M stocks and 1 + c in treated post-shock N_bind stocks. κ is the exit effect, c the intensive-margin effect. n/r = target not reached for κ ≤ 0.6.

## Table 1. MDE of the primary test, c = 0 (headline)

{block(0.0, "iut")}

## Table 2. MDE of the primary test, c = 0.20 (intensive-margin effect present)

τ_M here includes the common effect, so it is not the excess over N_bind.

{block(0.2, "iut")}

## Table 3. MDE of the CONFIRMED verdict (design gates included), c = 0

{block(0.0, "confirmed")}

## Table 4. Old test (τ_M only) against the new one, MDE κ

The old test is not valid when c > 0 (Table 6), so its small MDEs in the c = 0.2 rows are not power.

{md(["Binding stocks", "c", "α", "old 80", "new 80", "old 90", "new 90"], cmp_rows)}

## Table 5. Power curve of the new test, c = 0

{md(["κ"] + [f"{S} @ {al}" for al in (0.025, 0.0125) for S in S3], curve)}

## Table 6. Error rates (1,200 / 1,800 / 2,400 binding stocks)

{md(["Scenario", "old rejects, .025", "new rejects, .025", "new rejects, .0125", "CONFIRMED", "REFUTED"], plain(nrows))}

Monte Carlo s.e. at 20,000 replications: 0.0011 near 0.025, 0.0008 near 0.0125. The two "violation" rows are not nulls the test controls: see REPORT.md.

## Table 7. Cost of the comparison leg (no effect)

{md(["Binding stocks", "sd τ_M", "sd difference", "sd ratio", "mean s.e. ratio", "variance ratio", "correlation"], vif)}

The design value is sqrt(1 + n_M/n_Nbind) = sqrt(1.5) = 1.225 on the standard error, 1.5 on the variance.

## LaTeX drop-in: Table `pr:tab:power` (arm D rows copied from w182 v2, not rerun)

```latex
{T1}
```

## LaTeX drop-in: Arm T error rates (replaces the two arm-T rows of `pr:tab:fpr`)

```latex
{T2}
```
"""
def rng(vals): return f"{min(vals):.3f}" + " to " + f"{max(vals):.3f}"
bd = [x for x in C if x["key"] == "null_boundary" and x["c"] > 0]
text = r"""
## LaTeX drop-in: text

```latex
%% --- decision rule, Arm T
\textsc{Confirmed} in arm~T requires $p_{+,T}=\max\{p_+(\tau_M),\,p_+(\tau_M-\tau_{N,\mathrm{bind}})\}$ to pass the Holm step, where $N_{\mathrm{bind}}$ is the set of stocks with pre-pilot spread below \$0.05 outside $M$.

%% --- replaces the Arm T paragraph of "Reading the tables"
\emph{Arm T.} If all of about 2{,}400 pilot stocks have a binding spread, the test detects an excess rise in announcement variance of %(a)s\%% with 80\%% power at $\alpha=0.025$ and %(b)s\%% at the first Holm step $0.0125$. With half of them binding the figures are %(c)s\%% and %(d)s\%%. The comparison leg multiplies the standard error by about $1.22$ (variance by $1.5$). At the boundary $\tau_M=\tau_{N,\mathrm{bind}}>0$ the test rejects at %(e)s against a nominal $0.025$. This holds when a common intensive-margin effect adds the same amount of loss in both strata; if it is proportional and the loss level of $M$ differs from that of $N_{\mathrm{bind}}$, the test does not control its size: with $M$ $25\%%$ above, rejection is $0.055$ at $c=0.2$, $0.12$ at $c=0.5$ and $0.28$ at $c=1$.
```
""" % dict(a=round(100*mde(2400,0.0,.025,"iut",.8)["mde"]), b=round(100*mde(2400,0.0,.0125,"iut",.8)["mde"]),
           c=round(100*mde(1200,0.0,.025,"iut",.8)["mde"]), d=round(100*mde(1200,0.0,.0125,"iut",.8)["mde"]),
           e=rng([x["a0.025"]["reject_iut"] for x in bd]))
S2 = json.load(open("stress2.json"))
extra = "\n## Table 8. Level violation at larger c (2,400 binding stocks, 20,000 replications)\n\n" + md(["M loss level", "c", "rejects, .025", "CONFIRMED", "rejects, .0125"],
    [[f"×{x['extra']['m_base']}", x["c"], f"{x['a0.025']['reject_iut']:.3f}", f"{x['a0.025']['confirmed_iut']:.3f}", f"{x['a0.0125']['reject_iut']:.3f}"] for x in S2]) + "\n"
open("armT_power_v2.md", "w").write(doc + extra + text)
J["stress_large_c"] = S2
J["scripts"] = {f: open(f).read() for f in ("armT_sim.py", "stress2.py", "make_out.py")}
J["note"] = "mde[].field names the per-cell rate used; rules: iut = new test, v1 = tau_M only, confirmed = IUT verdict with gates"
json.dump(J, open("armT_power_v2.json", "w"), indent=1)
print("boundary IUT .025", rng([x["a0.025"]["reject_iut"] for x in bd]), ".0125", rng([x["a0.0125"]["reject_iut"] for x in bd]))
