#!/usr/bin/env python3
"""After the run: compares with the old record. compare_old.py OLD.jsonl PART PARTS
The old midpoints alpha_m, kappa_m are at the middle of a tile, which is an end point of two of our pieces: both are
recomputed there as balls. Old Hessian bounds must be consistent with the Hessian at the recommended strategy."""
import json, sys
import cert825_second as c
from cert825_second import Q, qa, arb
O = [json.loads(x)["cert"][0] for x in open(sys.argv[1])]
k, n = int(sys.argv[2]), int(sys.argv[3])
O = O[len(O) * k // n: len(O) * (k + 1) // n]
x = c.start_value(Q(O[0]["v_lo_frac"]))
bad, da, dk, dda, ddk = 0, 0.0, 0.0, 0.0, 0.0
for o in O:
    lo, hi = Q(o["v_lo_frac"]), Q(o["v_hi_frac"]); v = (lo + hi) / 2
    a, ka, _, _, a1, k1 = c.calibrate(qa(v), qa(v), x); x = (a, ka)
    da = max(da, abs(float(a - arb(o["alpha_m"])))); dk = max(dk, abs(float(ka - arb(o["kappa_m"]))))
    dda = max(dda, abs(float(a1 / arb(o["alpha_p"]) - 1))); ddk = max(ddk, abs(float(k1 / arb(o["kappa_p"]) - 1)))
    M = c.Model(qa(v), a, ka); z = arb(0); G = c.Rat(qa(v), qa(v))
    b = c.Base(*M.XY(z, z)); g = G.at(G.pt, z, z)[3]; p = M.lp_jet(z, z, z, z, b)[1]
    H = [g[i] - M.B * p[i] for i in range(3)]; det = H[0] * H[2] - H[1] * H[1]
    B = o["B_i"]
    ok = (H[0] < arb(o["max_HLL"]) and H[2] < arb(o["max_HII"]) and det > arb(o["min_detH"])
          and arb(B["L0"]) < M.l < arb(B["L1"]) and arb(B["I0"]) < M.I0 < arb(B["I1"]) and o["OPEN"] == 0)
    bad += not ok
print(json.dumps(dict(tiles=len(O), inconsistent=bad, max_abs_alpha=da, max_abs_kappa=dk, max_rel_alpha1=dda, max_rel_kappa1=ddk)))
