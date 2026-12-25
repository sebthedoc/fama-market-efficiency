#!/usr/bin/env python3
"""Reads the output only: exact cover of [9/50, 11/50] without gaps or overlaps, every bound negative, nothing open.
    check_output.py results/part_*.jsonl"""
import json, sys
from fractions import Fraction as Q
R = sorted((json.loads(x) for p in sys.argv[1:] for x in open(p)), key=lambda r: Q(r["v_lo"]))
assert Q(R[0]["v_lo"]) == Q(9, 50) and Q(R[-1]["v_hi"]) == Q(11, 50)
assert all(Q(a["v_hi"]) == Q(b["v_lo"]) for a, b in zip(R, R[1:]))
assert all(Q(r["v_lo"]) < Q(r["v_hi"]) and r["open"] == 0 and r["max_D"] < 0 and r["max_hess_eig"] < 0
           and min(r["hess_cells"], r["side_cells"], r["profit_cells"], r["gain_cells"]) > 0 for r in R)
w = [Q(r["v_hi"]) - Q(r["v_lo"]) for r in R]
print("pieces", len(R), "widths", {str(x): w.count(x) for x in sorted(set(w))}, "covered", sum(w))
print("largest upper bound of D on cells of the gain type", max(r["max_D"] for r in R))
print("largest upper bound of the larger Hessian eigenvalue", max(r["max_hess_eig"] for r in R))
print("cells", {k: sum(r[k] for r in R) for k in ("hess_cells", "side_cells", "profit_cells", "gain_cells")})
print("processor time of accepted pieces, s", round(sum(r["cpu_s"] for r in R), 1))
print("PASS")
