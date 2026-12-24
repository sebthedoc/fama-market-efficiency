#!/usr/bin/env python3
"""Certified values V_UB printed in the remark after the separation corollary.

Uses the interval functions of verify_poisson_separation.py (same directory) and
the stored witnesses in poisson_witness.json: key B for z = 0.98, 0.99, 1 and
key B05 for z = 0.5. No optimizer is run. Every test raises."""
import json, math, os, sys
import numpy as np, mpmath as mp
import verify_poisson_separation as V
et = np.array([0.0, 0.25, 0.55, 0.95, 1.45, 2.1, 3.0, 4.5, 7.0, 12.0])
ew = np.array([0.0, 0.35, 0.75, 1.25, 2.0, math.inf])
W = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'poisson_witness.json')))
def run(key, n_sub, points):
    r = V.certify_bound_b_terms_iv(*[np.array(a) for a in W[key]], et, ew, n_sub=n_sub)[:4]
    for z, printed in points:
        v = V.v_ub_hi_from_bounds(z, *r)[0]
        print('z', z, 'V_UB <=', V.fmt_ceil_dec(v, 10), 'printed', printed, flush=True)
        if not v <= mp.mpf(printed): raise SystemExit('FAIL at z=' + z)
run('B05', 128, [('0.5', '0.88428590')])
run('B', 256, [('0.98', '0.98196338'), ('0.99', '0.98270996'), ('1', '0.98344192')])
print('PASS')
