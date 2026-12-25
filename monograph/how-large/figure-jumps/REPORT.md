# The error that one person leaves when news comes in jumps (the computation behind Figure 7.1), 25 December 2026

## Verdict
With one trader and free trading the remaining error rises steadily from 0 (all news steady, q = 0) to 0.18 of V0 (all news in jumps of size 1) and to 0.33 (jumps of size 2). Larger, rarer jumps leave more error at every q. The curve steepens toward q = 1, with no sign of a break. Everything here is computed. Nothing is proved, and the ranges are judgements, not bounds.

One point is open: at q = 1 and size 1 this computation gives 0.18, and another program of ours gives 0.20 at the same surplus. The text of the chapter therefore says 0.18 to 0.20.

## Setting
dμ = −a μ dt + √(1−q) dW + d (compensated Poisson, size d, rate q/d²), a = 0.5, flow noise 1. So V0 = 1 for every q and d. F is the best surplus found and V the error of that strategy. Here q is the part of the news, measured by its variance, that comes in jumps, d the size of a jump, and V0 the mean square of the error without correction.

## Table (all points and ranges are in `table.csv`)
| q | F, d = 1 | V/V0, d = 1 (range) | F, d = 2 | V/V0, d = 2 (range) |
|---|---|---|---|---|
| 0 | 0.999 | 0 (known) | 0.999 | 0 (known) |
| 0.125 | 0.989 | 0.006 (0 to 0.012) | 0.988 | 0.016 (0.010 to 0.022) |
| 0.25 | 0.982 | 0.018 (0.012 to 0.024) | 0.973 | 0.032 (0.026 to 0.038) |
| 0.375 | 0.974 | 0.031 (0.025 to 0.037) | 0.955 | 0.053 (0.046 to 0.059) |
| 0.5 | 0.962 | 0.042 (0.036 to 0.048) | 0.934 | 0.078 (0.069 to 0.088) |
| 0.625 | 0.950 | 0.057 (0.050 to 0.064) | 0.907 | 0.109 (0.096 to 0.122) |
| 0.75 | 0.932 | 0.080 (0.070 to 0.090) | 0.872 | 0.147 (0.129 to 0.164) |
| 0.875 | 0.908 | 0.109 (0.096 to 0.122) | 0.823 | 0.201 (0.177 to 0.225) |
| 0.95 | 0.886 | 0.145 (0.128 to 0.163) | 0.774 | 0.255 (0.224 to 0.285) |
| 1 | 0.852 | 0.180 (0.158 to 0.201) | 0.701 | 0.330 (0.290 to 0.369) |

Every V lies below the bound 1 − F² (V0 = 1). F is found from below.

## Method
The program uses an exact filter on a grid, a centred policy network, training through the filter, and evaluation by long simulation under the public law. The flow moves by ±√D and each step is priced before its flow. Each run is a chain D = 0.01 (cold start), 0.005, 0.0025, 0.00125 (warm starts). For q = 1 the grid decays by exact index shifts, so it adds no artificial news; for q < 1 the Gaussian kernel is exact in mean and variance.

Limit D → 0: a line in D through the runs with D ≤ 0.005, all seeds pooled. Range: the spread of other fits (two finest steps; quadratic from 0.01; each seed alone), widened to at least 12 % of the value or 0.006, because the second pricing convention agrees no better than that. Two seeds per point; q = 1, d = 1 has five sets of runs (two seeds, two with the wider network, one with finer lumps). q = 0.95 has one seed and stops at D = 0.0025. Monte Carlo standard errors are at most 0.003 (F) and 0.002 (V).

## Checks
- q = 0 (exact F = 1, V = 0): F goes 0.965, 0.982, 0.990, 0.995 and V 0.073, 0.038, 0.020, 0.011. The fit leaves 0.002.
- q = 0.5, d = 1 against an earlier computation of ours: 0.042 and F 0.962, against 0.045 and 0.964.
- Small q is barely resolved: at q = 0.125 the finest run still shows 0.015 and the fit says 0.006.

## The other pricing convention agrees only loosely
Pricing each step *after* its flow converges more slowly (about √D), from above. It was run for d = 1 only, one seed:

| q | b (table) | a, finest D | a, limit if √D | a, limit if linear |
|---|---|---|---|---|
| 0.5 | 0.042 | 0.072 | 0.034 | 0.056 |
| 0.75 | 0.080 | 0.101 | 0.068 | 0.087 |
| 1 | 0.180 | 0.184 | 0.170 | 0.178 |

The two limits of a bracket the table value in the first two rows, widely. In the third both lie a little below it (0.170 and 0.178 against 0.180), well inside its range. For d = 2 there is no such check.

## The gap at q = 1: 0.18 here, 0.20 in the other program
Same surplus (0.852), different error. Ruled out in this program:
- time step (0.000625 gives 0.177);
- network width (96 instead of 48: 0.177 to 0.184);
- size of the decay lumps (halved: 0.185 against 0.185);
- grid smearing (the exact-shift grid gives what the linear grid of the earlier computation gave after correction);
- seed, training length and horizon (in the earlier computation).

Ruled out in the other program: the decay lumps (the script with lumps 2.5 and 5 times shorter gives 0.197 and 0.201).

Not explained. What still differs is the class of strategies (a quantile-transform block strategy there, a step of ±√D here) and how the error is read off. The surplus cannot decide it (standard error about 0.0012). At least one of the two may be biased or not yet good enough. The range at q = 1, d = 1 includes 0.20.

## What failed or is missing
- Stuck training. q = 0.25, d = 1, seed 2 ended 0.015 below seed 1 in surplus, with a *lower* error (0.017 against 0.025). It is left out and replaced by seed 3, which ended 0.006 below seed 1 with the same error. So at small q a single run is not to be trusted.
- A longer horizon for d = 2 and the other convention for d = 2 were not computed to the end.
- How steeply V rises as q → 1 is not determined. The values 0.95 rest on one seed.

The program itself is not in this folder.
