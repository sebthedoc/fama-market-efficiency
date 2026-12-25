# lambda = 0.015 (a = 10 lambda = 0.15, the same point): paused 25 Dec 07:51

## Sign so far: negative (preliminary; the verdict rule of DESIGN.md has NOT been applied)
Excess x 1e5, identity route, dt extrapolated (cubic), N = 256, fresh seeds 2000-2007, 3840 records.

| rule | (M, L) | excess | regression se | quadratic, 3 finest steps |
|---|---|---|---|---|
| best found | 15.416, 1.3582 | -4.92 | 0.24 | -4.70 |
| D3 | 15.23, 1.354 | -5.77 | 0.27 | -5.48 |

- **Uncertainty: take about +-1, not 0.24.** The cross-fit check (coefficients from one half applied to the other) is unstable:
  17 (23) for the best rule, -3.0 (4.7) for D3. A few records with control values up to 60 standard deviations drive it.
  Leaving out records beyond 15-30 standard deviations gives -4.7 to -5.3 (best rule) and -6.4 to -9.5 (D3) by cross-fit,
  and -4.9 to -5.9 by ordinary regression. Trimming is a diagnostic only (it can bias). All these stable values are negative.
- Rule search (N = 128, seeds 1100-1103): all 9 grid points negative, the largest at the centre (-4.67 (0.32));
  fitted maximum inside the grid. Best minus D3, paired: +0.85 (0.34).
- Realised x e route: 0.2 (20) and 16 (19). Consistent, but too coarse to say anything about the sign.
- First report, linear controls, 2.4e6 time units: -0.1 (4.9). Consistent.
- Not yet measured: the step, mesh, window, precision and filter terms. The pilot (N = 128) gave -4.8 (0.16) for D3's rule;
  1.0 from the -5.8 here, which also says the regression errors are too small.

## Done
36 of 36 rule-search chunks; 8 of 40 confirmation chunks for each of the two rules. All finished cleanly, none discarded.

## Left
32 + 32 confirmation chunks (N = 256), 16 step chunks (d/2), 4 chunks each of N = 512, window, N = 128, double,
filter strength 4; then result.py (run by the driver) writes RESULT.md. Roughly 3 h at 4 processes on a loaded machine.
When resumed, look at the cross-fit again with the full sample before trusting the standard error.

## To go on
    python3 run.py >> out/driver.log 2>&1
The driver skips finished chunks. PAR = 4 at the top of run.py sets the number of filter processes.

## Resumed 25 Dec 14:40; state at 15:43
- Cause of the extreme records found: short episodes of spurious density far out (|e| about 6), weighted by h^2 and e^4 in the
  new controls and by h e in the target. Fix: filt5.c sets the density to zero beyond |e| = EC (4), h* binaries.
- Running: "python3 q.py train1.json" (training/engineering runs, seeds 4200-4205, not part of any result).
- Next: freeze the estimator in DESIGN2.md (controls, coefficients from training only), then the evaluation runs.

## 25 Dec ~17:55: finished
DESIGN3 ran to the end; verdict NEGATIVE (RESULT.md, README.md). Nothing left running.
