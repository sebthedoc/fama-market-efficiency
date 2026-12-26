# Conjecture 3.8 of Amir, Baldasso and Beilin is false

Checked by Lean: `Main.lean`, theorem `not_conjecture38`, axioms propext, Classical.choice, Quot.sound.
No sorry, no native_decide; the integer certificate is checked by the kernel (some minutes).

## Counterexample
The clique K4, one of whose vertices x is joined by one edge to one vertex y_i in each of four copies of K121
(488 vertices). F(p) = P[x has opinion 1 at time t]. As t -> infinity, F(0.47) = 0.29696..., F(0.485) = 0.39959...,
F(0.5) = 0.5 (floating point), so F(0.485) exceeds the chord by 1.11e-3. Hence F is not convex on [0,1/2] for all large t.

## Why the chain is small
Degrees: x has 7, the other K4 vertices 3, y_i 121 (all odd: they do not poll themselves); the 120 inner vertices of a copy
have degree 120 (even), so each polls its whole copy. In copy i let m be the number of 1s among the inner vertices.
If m <= 59 they are bound for 0, if m >= 61 for 1, for ever. If m = 60 the copy is tied until either an inner vertex
disagreeing with y_i rings (the copy commits to y_i) or y_i rings (it takes x's opinion). So a copy has 6 classes
(committed 0, committed 1, tied; times y_i), and the state (x, number of 1s on the rest of K4, how many copies are in
each class) is a Markov chain: 1008 states.

## Proof
1. Integer tables L <= U and Phi on these states with, per ring of one of the 488 clocks: L subharmonic, U superharmonic,
   Phi shrinking by the factor 1 - 1/M. Induction on the number of rings: L - S Phi r^k <= S (E[1 at x after k rings] + 1)
   <= U + S Phi r^k.
2. n rate-one clocks form a Poisson process of rate n with a uniform vertex at each event, so the error at time t is
   at most E[Phi] exp(-488 t / M), which tends to 0.
3. Average over the i.i.d. initial opinions: the class of a copy is a binomial sum. At p = 94/200, 97/200, 100/200
   the integers satisfy U(0.47) + U(0.5) < 2 L(0.485). So for large t: F_t(0.485) > (F_t(0.47) + F_t(0.5))/2.

## Consequence (on paper, not in Lean)
The paper offers 3.8 as the majority form of Conjecture 3.7 (the density of the median opinion at x is non-decreasing on
[0,1/2]). That density is F_t' (threshold coupling, Proposition 2.2 of the paper), and on a finite graph F_t is a
polynomial in p; a non-convex F_t therefore has a decreasing density somewhere in [0,1/2]. So 3.7 is false as well.

## Not claimed
Conjectures 3.1 (answered earlier by Ferudun) and graphs that are vertex transitive are not touched.
