# Hard threshold at lambda = 0.015 (a = 0.15): verdict

**NEGATIVE.** Excess x 1e5 of the best hard threshold found: -5.252, standard error 0.167, sum of systematic differences 3.716; E + 3 se + B = -1.034.

| quantity | excess x 1e5 | se |
|---|---|---|
| best rule (15.416, 1.3582), 32 chunks | -5.252 | 0.167 |
| D3 rule (15.23, 1.354), 16 chunks | -5.506 | 0.363 |
| best rule at d/2, 8 chunks | -4.796 | 0.250 |

| acceptance | value | limit | passed |
|---|---|---|---|
| move when 10 most extreme records are removed | -0.074 | 0.167 | True |
| median of chunk means minus value | -0.233 | 0.334 | True |

| systematic term | difference x 1e5 | se |
|---|---|---|
| finer step (d/2 runs minus evaluation) | +0.456 | 0.300 |
| mesh N = 128 minus 256, paired | +0.562 | 0.495 |
| mesh N = 512 minus 256, paired | +0.134 | 0.405 |
| window H = 10 minus 5 (N 512 vs 256), paired | -0.061 | 0.379 |
| double minus single, paired | -0.200 | 0.329 |
| spectral filter 4 minus 16, paired | +0.537 | 0.401 |
| cut-off 3.5 minus 4, paired | -0.256 | 0.317 |
| cut-off 4.5 minus 4, paired | +1.510 | 0.522 |

| check | excess x 1e5 | se |
|---|---|---|
| level dt = 0.0005 (no extrapolation) | -73.903 | 0.302 |
| level dt = 0.001 (no extrapolation) | -146.256 | 0.329 |
| level dt = 0.002 (no extrapolation) | -301.334 | 0.377 |
| level dt = 0.004 (no extrapolation) | -647.817 | 0.588 |
| quadratic on the three finest steps | -5.006 | 0.396 |
| coefficients refitted on the evaluation records | -5.166 | 0.423 |
| cross-fit on the evaluation records | -5.222 | 0.430 |

Breakdown records dropped: 0 (best), 0 (D3), 0 (d/2). Records left out of the coefficient fit only: 0 and 0 (training).
