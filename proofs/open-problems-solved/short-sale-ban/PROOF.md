# Proof

## The market

Steps k = 1, 2, ... happen at times 1 - (1/2)^k, so they pile up at the end of trading, time 1. In every step the price either stops for ever or moves on. State k means: it stops in step k + 1. Write h = (1/2)^n.

| | moves on to | stops at |
|---|---|---|
| start of round n: price 3 - 2h | | |
| step 2n + 1 | 3 - (3/2)h (up by h/2) | 3 - (5/2)h (down by h/2) |
| step 2n + 2 | 3 - h (up by h/2) | 2 - (3/2)h (down by 1) |

The price is between 1/2 and 3. What is known at time t is in which step the price has stopped, if it has. All states have positive probability.

## The claim

f = V - 1, where V = 0 if the price stops in step 2n + 1 and V = 2^(n+1) if it stops in step 2n + 2. It is the outcome of a strategy without short sales: hold 2 * 4^n shares through step 2n + 1 if the price is still moving, and nothing through step 2n + 2. Beginning with 1, the first step of each round doubles the money or takes it all. The money is never below 0, so the strategy is admissible.

## Measures

Let G(k) be the probability that the price has not stopped after k steps. The price is a supermartingale exactly when

- G(2n+1) <= G(2n)/2, and
- (1 + h/2) G(2n+2) <= G(2n+1),

and a martingale when both are equalities. (The price is bounded, so local martingales are martingales.) The equalities fix G, so there is exactly one equivalent local martingale measure P.

*Every supermartingale measure gives E V <= 1.* The first line gives, for the first 2N states, sum of q(k) V(k) <= 1 - 2^N G(2N) <= 1.

*It is attained.* Let R stop the price in each step with probability 1/2: G(k) = (1/2)^k. Both lines hold. The sum is 1 - (1/2)^N, so E^R V = 1.

*Under P it is less.* Put c(n) = 2^n G(2n). Then c(0) = 1 and c(n+1) = c(n)/(1 + h/2). By induction c(n) >= (1 + 2h)/3: this needs 1 + 2h >= (1 + h/2)(1 + h), that is h >= h^2. So E^P V <= 1 - 1/3, and E^P f <= -1/3. (The exact value of E^P f is minus the product of 1/(1 + (1/2)^(n+1)) over n >= 0, about -0.419.)

Why it works: the only measure that makes the price fair stops it in the second step of a round so rarely that the doubling runs on, and part of the money is lost in the limit. A ban on short sales allows a price that drifts down in those steps. The holder of f has no shares then, so the drift costs nothing, and the doubling can be stopped in time.

This proves the statement in `Main.lean`.

## The first form of the question, and K against K̃ (on paper, not in Lean)

- Under R the value of the strategy is a supermartingale with constant expectation, so a martingale. By Theorem 4.8 of the paper ((iii) implies (i)), f is maximal in the sense of (i). By its Proposition 4.20, f is maximal in K: if f <= g and g is the outcome of an admissible strategy without short sales, then E^R g <= 0 = E^R f, so g = f.
- f is not maximal in K̃, where short sales are allowed. Let W be the martingale E^P[f | F_t], which begins at x = E^P f < 0. In every step the price has two possible moves of opposite sign, so W - x is the gain of a strategy that is constant through each step, and it is at least -1 - x > -1. It is admissible and ends at f - x > f in every state.
- There is an equivalent local martingale measure, so the market without the ban satisfies NFLVR. So NFLVR without the ban does not imply that claims maximal in the sense of (i) are maximal in K̃, and maximality in K does not imply maximality in K̃.
