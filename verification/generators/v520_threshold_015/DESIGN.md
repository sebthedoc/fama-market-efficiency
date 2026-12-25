# Sign of the hard threshold at lambda = 0.015: design, fixed before the production runs
Written 2026-12-25 06:55. Excess x 1e5 throughout.

## What the pilot already showed (not used in the result)
T = 2.9e5, seeds 901-906: D3's rule (M, L) = (15.23, 1.354) gave -4.8 (0.16). So the sign was seen before this design
was written. The sample sizes and the decision rule below do not depend on it and will not be changed.

## Cost
| design | processor hours for SE 1 | note |
|---|---|---|
| first report: linear controls, quadratic in dt, d = 0.001 | 22 | cubic step term left in |
| first report: linear controls, cubic fit, d = 0.0005 | 33 | |
| new: controls in dI, dI^2 - E, dI^3 - E, cubic fit | under 0.01 | pilot variance 3400 times smaller |

- Antithetic pairs: no gain. (W, B) -> (-W, -B) gives the mirrored path with the same surplus (correlation +1).
- Common random numbers: cannot shrink the error of a level; used for all differences (mesh, window, precision, rule).
- Better control: yes. The leftover variance grew linearly with dt, i.e. it was second-order noise inside a step.

## Runs
Filter: filt3.c (filt.c plus the controls), levels dt = d, 2d, 4d, 8d with d = 0.0005, cubic fit in dt, each level
regressed on its own controls. Chunk: T = 4.8e4 (8 paths x 60 records of 100).
1. Rule: is D3's (M, L) the best hard threshold? 3 x 3 grid, M x (0.92, 1, 1.08), L x (0.98, 1, 1.02), N = 128,
   4 chunks each, common seeds 1100-1103. Quadratic fit; its maximum is (M*, L*). If it falls outside the grid,
   recentre once on the clipped point (seeds 1200-1203); if still outside, take the best evaluated point.
2. Confirmation, fresh seeds 2000-2039, N = 256, H = 7: 40 chunks at (M*, L*) and 40 at D3's rule (T = 1.9e6 each).
3. Systematic terms, at (M*, L*):
   - step: 16 chunks at d = 0.00025 (seeds 3000-3015) minus the confirmation;
   - paired on the noise of confirmation chunks 0-3: N = 128 and N = 512 (mesh), H = 14 with N = 512 (window),
     double precision, spectral filter strength 4 instead of 16.
Estimate: about 8 processor hours. No sample is extended.

## Decision rule
E = excess at (M*, L*) from step 2, se its standard error, B = sum of the absolute values of the six systematic
differences. NEGATIVE if E + 3 se + B < 0. POSITIVE if E - 3 se - B > 0. Otherwise UNDETERMINED.
Records with a filter breakdown (non-finite, v outside (0.05, 25), |surplus| > 6, |e^2 - v| > 8) are dropped at all
step sizes and counted.
"Best hard threshold" means the local maximum next to D3's rule; no global search.

## Change after the start (06:59)
Machine overloaded: at most 4 filter processes, one thread each (was 8-15). Runs, seeds, samples and the decision rule are unchanged.
