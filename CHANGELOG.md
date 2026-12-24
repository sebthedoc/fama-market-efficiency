# Changelog

Edition history of *The Price of Being Right*. Current statements and their scope are in the monograph and in [`claims_v400.json`](claims_v400.json).

## v40.1

- Consistency audit of 106 items and a shorter abstract.

## v40.0 (Ledger L)

- Round trips with a moving fundamental (Section 7.15, Theorem 7.84): with `N >= 2` insiders there are no profitable round trips on any transition solution, for all primitives, so the capacity cap of `v39.0` is removed. With `N = 1` this is proved only in explicit ranges, and the older gap certificate fails on a computed solution (floating point).
- Mimicry principle (Section 10.13): every equilibrium of the on-demand capacity game whose price rule is square integrable on Brownian paths earns surplus `Pi >= F_c(2k/pi)` (`0.4656` at the benchmark `sigma_z = Sigma = 1`, `a = 1/4`, `k = 1/10`), and no stationary equilibrium has a constant-impact linear price. No equilibrium is shown to exist.
- Threshold rules (Section 10.14): the gap between the best threshold rule found and `F_c(k/3)` changes sign near `a_* ~ 0.15` to `0.16`. Numerical only.
- Two Lean 4 cores (`lean/v400_cores/`): the sharp reverse Pinsker constant on every finite simplex, and the Jacobi lot-corner round-trip algebra (conditional on an assumed transition path). Sections 7.15, 10.13 and 10.14 have no Lean core.

## v39.0 (Ledger K)

- Push decoys (Section 10.12): for every `a >= 0`, privately randomised push decoys with exact retraction attain profit at least `F` at variance `V <= C F / ln(1/F)`. This settles the Brownian case `a = 0` in the negative.
- No decoy or silent-state burst profile is incentive compatible in the capacity game, and every rational-coin equilibrium of the push decoy has negative profit.
- Independent private signals at generic costs (Section 7.14): the best-response gain falls geometrically to rounding error in all 34 tested economies (observed, not proved).
- Round trips on transition paths: `Q <= 0` proved for every lot-corner solution at every capacity rent, and below an explicit capacity threshold for a moving fundamental.
- Threshold ceiling study completed: 11 of 11 runs, pooled 0.56006 (s.e. 0.00002) against `F_c(k/3) = 0.55848` (floating point).
- Three Lean 4 cores (`lean/v390_cores/`).

## v38.0 (Ledger J)

- Correction: the transition proposition `jbs:prop:path` (Proposition 7.33) of `v36.0` and `v37.0` was false for time-varying price coefficients. No published number is withdrawn.
- Question (O2) decided in the negative: privately randomised decoy bursts leave no variance floor linear in the profit (prescribed profiles, not equilibria).
- A Law I verification theorem, the sharp constant `K(q) = L(q_min)`, independent private signals in closed form on a one-parameter family of costs, transition existence near the largest capacity rent, and closed loops without delay.
- Three Lean 4 cores (`lean/v380_cores/`).
