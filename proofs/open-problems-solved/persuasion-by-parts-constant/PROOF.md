# Proof

## Instance
p in (0,1], ε = p²/100000. Sources 1 and 2: 1/2 − 2ε with probability 2p/3, 1/2 − 9ε with probability p/3,
0 otherwise. Source 3: 200 with probability λ/200, 0 otherwise, λ = (20/3) ε p² (200/199). Cutoff 1. q = 8p²/9.

## Joint
Pool: source 3 high, or sources 1 and 2 both high and not both at 1/2 − 9ε. Its probability is at least 8p²/9 = q.
On the part with source 3 low, E[(X − 1); pool] is −(20/3) ε p² times (1 − λ/200); on the part with source 3 high it is
at least 199 λ/200 = (20/3) ε p². So the mean of X on the pool is at least 1.

## Product
Posterior means Y_i, independent. Put D_i = (1/2 − Y_i)/ε for i = 1, 2. The receiver acts iff Y_3 ≥ ε(D_1 + D_2).
Claim: F(y) = P(D_1 + D_2 ≤ y) ≤ 0.116 p² y for all y ≥ 0. Then, Y_3 being independent of (D_1, D_2), nonnegative,
with mean λ: P(act) = E F(Y_3/ε) ≤ 0.116 p² λ/ε = 0.116 (20/3)(200/199) p⁴ ≤ 0.99 (8p²/9)².

## The claim
Given a signal of source i let h = P(value high), and among high values let V = P(value is 1/2 − 9ε), so V in [0,1].
Then D = (1 − h)/(2ε) + h (2 + 7V), and D ≥ 2. Under the law of the signal given "high" (density h/p), E V = 1/3.
If D ≤ y ≤ 1/(4ε): h ≥ 1 − 2εy and 2 + 7V ≤ y.

- y < 4: F = 0.
- y > 1/(4ε): 0.116 p² y > 1.
- 40 < y ≤ 1/(4ε): h ≥ 1/2 at both sources, each of probability at most 2p, so F ≤ 4p² ≤ 0.116 p² · 40.
- 4 ≤ y ≤ 40: the change to the laws given "high" costs at most (p/(1 − 2εy))², so
  F(y) ≤ (p/(1 − 2εy))² P(V_1 + V_2 ≤ z), z = (y − 4)/7, V_1, V_2 independent in [0,1] with mean 1/3.
  By the lemma this is at most (3/26) y p²/(1 − 2εy)², and (3/26)/(1 − 80ε)² ≤ 0.116.

## Lemma
For z ≥ 0: P(V_1 + V_2 ≤ z) ≤ (12 + 21 z)/26.
z ≥ 2/3: the right side is at least 1. Else condition on V_1 = v; the term is 0 if v > z, and otherwise
P(V_2 ≤ z − v) ≤ min{1, (2/3)/(1 − z + v)} (Markov on 1 − V_2).
- z ≤ 1/3: this is at most (2/3)(1 − v)/(1 − z) (because (1 − v)(1 − z + v) − (1 − z) = v (z − v) ≥ 0).
  Expectation: (4/9)/(1 − z) ≤ (12 + 21 z)/26.
- 1/3 < z < 2/3: it is at most z + 2/3 − v (for z − v ≤ 1/3 because u (1/3 − u) ≥ 0 with u = z − v; else because
  z + 2/3 − v > 1). Expectation: z + 1/3 ≤ (12 + 21 z)/26, as z ≤ 2/3.  ∎

## What the numbers are
The best product experiment found sends no information about which high value was seen; its ratio to q² is near
405/416 = 0.9736. The bound 0.99 has slack for ε and for source 3 having the finite value 200.
