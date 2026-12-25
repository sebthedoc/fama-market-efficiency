# lambda = 0.015: second design, estimator fixed before the evaluation runs (2026-12-25 15:43)
Excess x 1e5. Supersedes the estimator of DESIGN.md; its finished runs are not repeated and not part of the result.

## Why
The first estimator fitted 44 regression coefficients on the same records it averaged. A few records with controls up to
60 sd (spurious mass far out in the filter, weighted by h^2 and e^4) made it depend on them: cross-fit 17 (23).

## What had been seen when this was written
All earlier runs, and the training pilot below, give about -5 to -6. So the sign was not blind. The sizes, the
estimator and the rules below are fixed now and are applied to seeds never run before.

## Estimator
- Filter filt4.c: filt3.c plus a fixed definition of a normal state (density >= -0.001, mass beyond |e| = 4 <= 1e-4,
  0 <= c <= 2.5, |hbar| <= 10, v <= 3). In any other step the controls are switched off. The switch depends only on the
  state at the start of the step, so each control keeps mean zero; the surplus itself is never touched.
- Window H = 5, N = 256, dt = d, 2d, 4d, 8d with d = 0.0005, cubic in dt.
- Controls: the 40 martingale sums only (boundary differences dropped). Coefficients fitted once per step size on the
  training seeds 4101-4106 (at d/2: 4201-4203), leaving out of the fit records with any control beyond 15 sd, then FROZEN.
- Value = mean over evaluation records of (surplus - coefficients . controls); no record is left out except filter
  breakdowns (rule as before). Standard error = sd of the chunk means / sqrt(number of chunks).
  Unbiased for any frozen coefficients, given an exact filter; the filter's error is what the checks below measure.

## Acceptance (fixed now)
(a) Removing the 10 most extreme adjusted records moves the value by less than 1 se.
(b) The median of the chunk means is within 2 se of the value.
If (a) or (b) fails for the best rule, the statement is: the sign cannot be had this way.

## Samples (fixed, never extended)
Best rule (15.416, 1.3582): 64 chunks, seeds 5000-5063. D3 rule (15.23, 1.354): 32 chunks, seeds 5000-5031.
Finer step: 16 chunks at d/2, seeds 6000-6015. Paired on seeds 5000-5003: N = 128 and N = 512 (mesh),
H = 10 with N = 512 (window), double precision, spectral filter strength 4.

## Verdict
E = value for the best rule, B = sum of |step, mesh (two), window, precision, filter differences|.
NEGATIVE if E + 3 se + B < 0; POSITIVE if E - 3 se - B > 0; otherwise UNDETERMINED.
"Best hard threshold" = the maximum found by the 3 x 3 search around D3's rule (all nine points were negative).

## Time
165 processor seconds per chunk of T = 4.8e4; about 7.5 processor hours; about 2 h at 6 processes.
Total CPU of the machine held at 80-90 %, at most 9 processes.
