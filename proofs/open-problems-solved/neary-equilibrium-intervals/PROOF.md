# Two ordered equilibria without a common starting point

## Counterexample

Take three players with action set `{0,1,2}`. For the two opponents' actions `(a,b)`, set the unique best response to `0` at `(0,0)`, to `2` at `(2,2)`, and to `1` at every other pair. Player `i`'s payoff at profile `x` is

`u_i(x) = 2 x_i BR_i(x_{-i}) - x_i^2 + 4 x_j x_k`,

where `j,k` are the other two players. For fixed opponents, the final term is constant and the first two terms are a strictly concave quadratic with unique maximizer `BR_i`. The response map is nondecreasing. Lean checks full lattice supermodularity, increasing differences, unique best responses, and that `(0,0,0)` and `(2,2,2)` are distinct comparable pure equilibria.

For every profile `z`, either at most one player chooses `2`, or at least two players choose a positive action. In the first case, every strictly improving upward move preserves “at most one 2,” so no upward path can end at `(2,2,2)`. In the second case, every strictly improving downward move preserves “at least two positive actions,” so no downward path can end at `(0,0,0)`. Thus no profile has the requested pair of contagion endpoints. The argument covers every revision order, and also covers jumping to the unique best response because such a jump is strictly profitable whenever it is eligible. `Main.lean` also checks the simultaneous best-response reading and the weaker equilibrium-envelope conclusion.

## Why the binary proof does not extend

Neary's Step 3 uses that if `D(z)_i` is the high action and `x_i` is low, then player `i` is already best responding at `z`: with two actions, a best response at least as high as `D(z)_i` must equal the current high action. With three actions, monotonicity only gives `BR_i(z_{-i}) ≥ D(z)_i`; it need not equal `z_i`. The finite example above shows the desired conclusion itself fails.

## Order independence of the process

For an upward process, each legal revision raises one coordinate, so finiteness guarantees termination. Call a profile `p` an upper-stable bound when `BR_i(p_{-i}) ≤ p_i` for every player. Any path from `z` stays below every upper-stable bound `p ≥ z`: if a player revises at `w ≤ p`, monotonicity gives `BR_i(w_{-i}) ≤ BR_i(p_{-i}) ≤ p_i`. Hence every terminal profile is the least upper-stable bound above `z`, and all revision orders have the same end. Dually, a terminal downward profile is the greatest lower-stable bound below `z`, so the downward endpoint is also order independent. This argument is written here; the current Lean file formalizes all paths and the counterexample but does not separately define a unique endpoint operator.

## Two players

A search by computer through all systems of monotone best responses for two players with two, three and four actions (9, 100 and 1,225 systems) found no counterexample.
