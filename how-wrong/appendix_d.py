#!/usr/bin/env python3
"""appendix_d.py DATA_DIR: redo the two conversions of Appendix D (how alike are mistakes).

Part 1 starts from the numbers printed in Kumar and Lee (2006), Table II, Panel B, and Kumar and Lee (2004),
p. 9, typed in below. Part 2 starts from public files that are not shipped here; put them in DATA_DIR:

  SPFmicrodata.xlsx   Federal Reserve Bank of Philadelphia, Survey of Professional Forecasters, individual answers
  routputqvqd.xlsx, pqvqd.xlsx, cpiqvmd.xlsx, rucqvmd.xlsx   the same bank, real-time data set
    https://www.philadelphiafed.org/surveys-and-data  (historical data of the survey; real-time data files)
  TB3MS.csv, GS10.csv   https://fred.stlouisfed.org/graph/fredgraph.csv?id=TB3MS  (and id=GS10)

The files are revised over time. The numbers printed in the appendix come from the files downloaded on
14 December 2026; their SHA-256 sums are printed, so a different download is seen at once.

Needs Python 3 and numpy. Runs in about a minute. Exit code 1 if a number is further from the printed one
than 0.02 (0.0002 for the implied likeness of Part 1)."""
import hashlib
import math
import pathlib
import re
import sys
import zipfile
from xml.etree import ElementTree as ET

import numpy as np

FILES = ["SPFmicrodata.xlsx", "routputqvqd.xlsx", "pqvqd.xlsx", "cpiqvmd.xlsx", "rucqvmd.xlsx", "TB3MS.csv",
         "GS10.csv"]
NS = "{http://schemas.openxmlformats.org/spreadsheetml/2006/main}"
RNS = "{http://schemas.openxmlformats.org/officeDocument/2006/relationships}"
bad = []
rounding = []  # within tolerance, but another second decimal than the printed one


def check(label, got, printed, tol):
    if not abs(got - printed) <= tol:
        bad.append("%s: computed %.4g, printed %.4g" % (label, got, printed))


# ---------------------------------------------------------------- reading the files


def sheets(path, wanted=None):
    """name -> list of rows (dict column index -> value) of an .xlsx file, standard library only."""
    z = zipfile.ZipFile(path)
    strings = []
    if "xl/sharedStrings.xml" in z.namelist():
        for si in ET.fromstring(z.read("xl/sharedStrings.xml")).iter(NS + "si"):
            strings.append("".join(t.text or "" for t in si.iter(NS + "t")))
    rels = {r.get("Id"): r.get("Target") for r in ET.fromstring(z.read("xl/_rels/workbook.xml.rels"))}
    out = {}
    for s in ET.fromstring(z.read("xl/workbook.xml")).iter(NS + "sheet"):
        name = s.get("name")
        if wanted and name not in wanted:
            continue
        target = rels[s.get(RNS + "id")].lstrip("/")
        target = target if target.startswith("xl/") else "xl/" + target
        rows = []
        with z.open(target) as fh:
            for _, el in ET.iterparse(fh):
                if el.tag != NS + "row":
                    continue
                row, col = {}, -1
                for c in el.findall(NS + "c"):
                    ref = c.get("r")
                    if ref:
                        col = 0
                        for ch in re.match(r"[A-Z]+", ref).group(0):
                            col = 26 * col + ord(ch) - 64
                        col -= 1
                    else:
                        col += 1
                    v, t = c.find(NS + "v"), c.get("t")
                    if t == "s":
                        row[col] = strings[int(v.text)]
                    elif t == "inlineStr":
                        row[col] = "".join(x.text or "" for x in c.iter(NS + "t"))
                    elif v is not None:
                        row[col] = v.text
                rows.append(row)
                el.clear()
        out[name] = rows
    return out


def num(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return math.nan


def qnum(year, quarter):
    return 4 * int(year) + int(quarter) - 1


def quarterly(values_by_month):
    """quarter -> mean of its three months; a quarter with fewer than three is left out."""
    acc = {}
    for q, v in values_by_month:
        if math.isfinite(v):
            acc.setdefault(q, []).append(v)
    return {q: sum(v) / 3 for q, v in acc.items() if len(v) == 3}


def first_release(path, growth):
    """quarter -> value as first published: the first vintage of the next quarter (else of the one after)."""
    rows = next(iter(sheets(path).values()))
    head = rows[0]
    vintages = {}
    for col, name in head.items():
        m = re.search(r"(\d\d)([QM])(\d+)$", str(name))
        if col and m:
            y = int(m.group(1)) + (1900 if int(m.group(1)) > 40 else 2000)
            k = int(m.group(3)) if m.group(2) == "Q" else (int(m.group(3)) - 1) // 3 + 1
            vintages.setdefault(qnum(y, k), col)  # first vintage in the quarter
    series = {}
    for v, col in vintages.items():
        obs, monthly = [], False
        for r in rows[1:]:
            d = str(r.get(0, ""))
            m = re.match(r"(\d{4}):(Q?)(\d+)$", d)
            if not m:
                continue
            if m.group(2):
                obs.append((qnum(m.group(1), m.group(3)), num(r.get(col))))
            else:
                monthly = True
                obs.append((qnum(m.group(1), (int(m.group(3)) - 1) // 3 + 1), num(r.get(col))))
        series[v] = quarterly(obs) if monthly else {q: x for q, x in obs if math.isfinite(x)}
    quarters = sorted({q for s in series.values() for q in s})
    out = {}
    for t in quarters:
        for v in (t + 1, t + 2):
            s = series.get(v)
            if s is None or t not in s:
                continue
            if growth:
                if t - 1 not in s:
                    continue
                out[t] = 100 * ((s[t] / s[t - 1]) ** 4 - 1)
            else:
                out[t] = s[t]
            break
    return out


def market_rate(path):
    obs = []
    for line in path.read_text().splitlines()[1:]:
        d, v = line.split(",")[:2]
        obs.append((qnum(d[:4], (int(d[5:7]) - 1) // 3 + 1), num(v)))
    return quarterly(obs)


# ---------------------------------------------------------------- part 1: from groups to persons


def part1():
    n = np.array([500, 1000, 1500, 2000, 2500, 5000.0])
    r = np.array([0.147, 0.210, 0.272, 0.326, 0.365, 0.496])
    implied = r / (n * (1 - r) + r)
    print("Part 1. Likeness of two persons from the correlation of random groups")
    for size, corr, rho, printed in zip(n, r, implied, (3.4, 2.7, 2.5, 2.4, 2.3, 2.0)):
        print("  group %5d  r = %.3f  implied rho = %.2f e-4" % (size, corr, 1e4 * rho))
        check("implied rho, group %d" % size, rho, printed * 1e-4, 2e-5)

    def fit(share):
        """rho with the least sum of squares over the six columns (golden section on log rho)."""
        def loss(u):
            rho = math.exp(u)
            return float(((rho / (rho + (1 - rho) / (share * n)) - r) ** 2).sum())
        a, b, g = math.log(1e-6), math.log(5e-2), (math.sqrt(5) - 1) / 2
        for _ in range(100):
            c, d = b - g * (b - a), a + g * (b - a)
            a, b = (a, d) if loss(c) < loss(d) else (c, b)
        return math.exp((a + b) / 2)

    size_factor = (8779 / 5239) ** 2  # lognormal trade sizes: mean square over squared mean
    print("  trade sizes: mean 8779, median 5239 dollars; lognormal mean square / squared mean = %.2f" % size_factor)
    check("size factor", size_factor, 2.81, 0.01)
    for label, share, printed_rho, printed_count in (
            ("all clients trade, equal sizes", 1.0, 2.33e-4, 4300),
            ("29 per cent trade in a month", 0.29, 8.0e-4, 1200),
            ("29 per cent trade, lognormal sizes", 0.29 / size_factor, 2.25e-3, 440)):
        rho = fit(share)
        print("  %-36s rho = %.3g, 1/rho = %.0f" % (label, rho, 1 / rho))
        check(label, rho / printed_rho, 1.0, 0.01)
        two_figures = float("%.1e" % (1 / rho))  # the appendix says "about", to two figures
        check(label + ", 1/rho to two figures", two_figures, printed_count, 0.5)


# ---------------------------------------------------------------- part 2: professional forecasters

# printed: variable -> (lower bounds for 0..3 quarters ahead, number of forecasters, 95% bounds; None = "below 0")
PRINTED = {
    "RGDP": ("real growth", (0.05, 0.01, 0.09, 0.07), 38, (None, None, None, None)),
    "PGDP": ("GDP deflator", (0.01, 0.00, 0.04, 0.08), 38, (None, None, None, None)),
    "CPI": ("consumer prices", (0.38, 0.04, -0.03, -0.03), 38, (0.14, None, None, None)),
    "UNEMP": ("unemployment", (0.19, 0.24, 0.31, 0.32), 38, (0.14, 0.10, 0.12, 0.08)),
    "TBILL": ("three-month rate", (0.11, 0.20, 0.35, 0.50), 34, (0.06, 0.05, 0.14, 0.32)),
    "TBOND": ("ten-year rate", (0.15, 0.25, 0.33, 0.40), 36, (0.06, 0.05, 0.07, 0.11)),
}


def bound(z):
    """z: columns F, previous F for the same target, y, mean squared error, mean product of errors."""
    F, prev, y, s2, cross = z.T
    err = y - F
    X = np.column_stack([np.ones(len(F)), F - prev])
    coef = np.linalg.lstsq(X, err, rcond=None)[0]
    fit = X @ coef
    Q = max(0.0, float((fit ** 2).mean() - 2 / len(F) * ((err - fit) ** 2).mean()))
    U = float((err ** 2).mean()) - Q  # the most the surprise can be
    return (cross.mean() - U) / (s2.mean() - U)


def part2(data):
    real = {"RGDP": first_release(data / "routputqvqd.xlsx", True),
            "PGDP": first_release(data / "pqvqd.xlsx", True),
            "CPI": first_release(data / "cpiqvmd.xlsx", True),
            "UNEMP": first_release(data / "rucqvmd.xlsx", False),
            "TBILL": market_rate(data / "TB3MS.csv"), "TBOND": market_rate(data / "GS10.csv")}
    book = sheets(data / "SPFmicrodata.xlsx", wanted=set(PRINTED))
    covid = range(qnum(2020, 1), qnum(2021, 4) + 1)
    rng = np.random.default_rng(20261225)
    print("Part 2. Professional forecasters; target quarters of 2020 and 2021 left out unless said")
    print("  forecast of       ahead surveys number  rho at least  95% bound  worth at most  with 2020-21")
    for var, (label, printed_rho, printed_n, printed_low) in PRINTED.items():
        head = {name: col for col, name in book[var][0].items()}
        panel = {}  # horizon -> survey quarter -> forecasts
        for row in book[var][1:]:
            year, quarter = num(row.get(head["YEAR"])), num(row.get(head["QUARTER"]))
            if not (math.isfinite(year) and math.isfinite(quarter)):
                continue
            s = qnum(year, quarter)
            for h in range(5):
                x = num(row.get(head["%s%d" % (var, h + 2)]))
                if var in ("RGDP", "PGDP"):  # levels: annualised growth over the quarter before
                    b = num(row.get(head["%s%d" % (var, h + 1)]))
                    x = 100 * ((x / b) ** 4 - 1) if b > 0 else math.nan
                if math.isfinite(x):
                    panel.setdefault(h, {}).setdefault(s, []).append(x)
        for h in range(4):
            rows = {False: [], True: []}
            numbers = []
            for s in sorted(panel[h]):
                x, t = np.array(panel[h][s]), s + h
                if len(x) < 3 or t not in real[var]:
                    continue
                if t not in covid:
                    numbers.append(len(x))
                before = panel[h + 1].get(s - 1)
                if not before:
                    continue
                y, m = real[var][t], len(x)
                e = x - y
                item = (x.mean(), float(np.mean(before)), y, (e ** 2).mean(),
                        (e.sum() ** 2 - (e ** 2).sum()) / (m * (m - 1)), t // 4)
                rows[True].append(item)
                if t not in covid:
                    rows[False].append(item)
            z, kept = np.array(rows[False]), np.array(rows[True])
            years = np.unique(z[:, 5])
            blocks = [z[z[:, 5] == a, :5] for a in years]
            draws = [bound(np.vstack([blocks[i] for i in rng.integers(0, len(years), len(years))]))
                     for _ in range(1999)]
            rho, low, count = bound(z[:, :5]), float(np.quantile(draws, 0.05)), float(np.mean(numbers))
            worth = "%.1f" % (1 / ((1 - rho) / count + rho)) if rho > 0 else "--"
            print("  %-17s %5d %7d %6.1f %13.3f %10.3f %14s %13.3f"
                  % (label, h, len(z), count, rho, low, worth, bound(kept[:, :5])))
            tag = "%s, %d ahead" % (label, h)
            if round(rho, 2) != printed_rho[h]:
                rounding.append("%s: computed %.3f, printed %.2f" % (tag, rho, printed_rho[h]))
            check(tag + " bound", rho, printed_rho[h], 0.02)
            check(tag + " number", count, printed_n, 1.0)
            if printed_low[h] is None:
                if not low < 0:
                    bad.append("%s: 95%% bound %.3f, printed as below 0" % (tag, low))
            else:
                check(tag + " 95% bound", low, printed_low[h], 0.02)


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    data = pathlib.Path(sys.argv[1])
    missing = [f for f in FILES if not (data / f).is_file()]
    if missing:
        sys.exit("missing in DATA_DIR: " + ", ".join(missing))
    part1()
    print("Data files")
    for f in FILES:
        print("  %s  %s" % (hashlib.sha256((data / f).read_bytes()).hexdigest(), f))
    part2(data)
    for r in rounding:
        print("second decimal:", r)
    for b in bad:
        print("DIFFERS", b)
    print("all numbers within tolerance of the appendix" if not bad else "%d numbers differ" % len(bad))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
