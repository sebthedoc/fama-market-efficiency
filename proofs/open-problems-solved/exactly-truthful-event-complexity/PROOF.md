# Exactly truthful selection with O(n log(1/δ)/ε²) events (a part of the question)

## Theorem
For every n ≥ 2 there is a strictly truthful mechanism M (Definitions 1 and 2 of the source) such that
for all 0 < ε ≤ 1, 0 < δ < 1 and every m ≥ 26000 n (1 + ln(1/δ))/ε², M is (ε, δ)-accurate.

Against the source's bound for ELF, 5(n − 1) ln(4(n − 1)/δ)/ε², this number is smaller only when ln n is
above about 5000: the improvement is in the order for n large enough.

## Mechanism
A knockout bracket with L = ⌈log₂ n⌉ rounds (the forecasters stand in the first n of 2^L slots; a
forecaster with an empty opposite side goes through). Round k = 0, ..., L−1 has 2^(L−1−k) matches.
Each event is given at random, independently, to one match or to none: a fixed match of round k gets
it with probability π_k = (4/5)^k / (5·2^(L−1−k)). These sum to at most 1. In a match of a against b,
each of its events gives one point to a with probability 1/2 + (S(r_a, y) − S(r_b, y))/4, otherwise
to b (S the quadratic score). More points wins; equal numbers, a coin. M does not depend on ε or δ.

## Strictly truthful
Fix the assignment of events. The forecaster i wins if it wins its match in every round, against
whoever comes out of the opposite side. The chance to pass round k depends only on the outcomes of the
events of i's match and of the matches inside the opposite subtree. These sets are disjoint for
different k, and i believes the events independent, so i's chance to win is the product over k of the
expected chances to pass round k. The reports of i do not change who comes out of the opposite side
(i is not there). In one match the expected chance to win is the chance of a majority of independent
points, where the point of event t goes to i with probability 1/2 + (E S(r_it) − E S(r_bt))/4. This is
increasing in each such probability, and each is uniquely maximal at r_it = p_it (strictly proper
score). So every factor is maximal at the truth. It is strictly smaller for a report that differs at
an event t whenever t falls into i's final, which has positive probability.

## Accurate
Let i* be a most accurate forecaster, ε_k = (ε/6)(5/6)^k (sum at most ε). Call the match of a
against b in round k an upset if a_a − a_b > ε_k and b wins. Follow the branch of i*: it starts with
i*; in each round the forecaster it carries either wins, or loses to one who is at most ε_k less
accurate, unless there is an upset. So the final winner is ε-optimal unless some pair that can meet on
this branch has an upset. In round k at most 2^k·2^k = 4^k pairs can meet (no conditioning on who did
meet: all pairs are counted).

One pair. Put λ = ε_k/4 and Z_t = +1, −1 or 0 as event t gives a point to b, to a, or is not in this
match. P(b wins) ≤ E exp(λ ΣZ_t). The Z_t are independent over t (assignment, outcome, lottery), and
E[S(p_b) − S(p_a)] = −d_t with d_t = (p_bt − θ_t)² − (p_at − θ_t)², whose mean over t is a_a − a_b.
So E exp(λZ_t) = 1 + π_k (cosh λ − 1 − (d_t/2) sinh λ), and
P(b wins) ≤ exp(π_k m (cosh λ − 1 − (ε_k/2) sinh λ)) ≤ exp(−π_k m ε_k²/16),
using cosh λ − 1 ≤ λ² and sinh λ ≥ λ. With m as stated, π_k m ε_k²/16 = m ε² (10/9)^k/(2880·2^(L−1))
≥ (3k+1) ln 2 + ln(1/δ) (because 2^(L−1) < n and (10/9)^k ≥ (k+1)/4). So the probability of an upset
on the branch is at most Σ_k 4^k·δ·2^(−3k−1) < δ. QED

## What is not done
The question asks for the optimal order O(log(n/δ)/ε²). This mechanism needs order n. In a bracket
the matches that can influence one another must use different events, and there are n − 1 matches, so
this design cannot go below order n.
