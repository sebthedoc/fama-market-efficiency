# Programs of Certificate 8.24

The certificate (v = 0.20, every window of length at least 100) is carried by
- `g4_window.py`: the common part,
- `outer_g4_window.py`: item 1, output `outer_g4_window.out` (under a minute),
- `inner_g4_window.py`: items 2 and 3, output `inner_g4_window.out` (about three minutes).

They end with exit code 0 only if every check passes and stop under `python -O`.

Earlier test at horizon 160, inside the certificate: `repro_g4_m_outer.py`, `repro_g4_h159_h160.py` (its items 1 and 4).

Superseded, kept as history: `verify_g4_h2o3_fixed.py`, `repro_w104_g4.py`. Their recalibration at finite horizon
(`solve_finite_H_tangency_iv`, `solve_finite_H_tangency_exact_iv`) uses equations that differ from the first-order
conditions by terms of relative size e^{-aH}. Their record is `../records/w104_g4_h2o3_fixed.json`; `repro_w104_g4.py`
looks for it in its own directory, so it does not start from this folder as it stands.
