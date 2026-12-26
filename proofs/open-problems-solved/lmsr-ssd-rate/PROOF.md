# Proof

## 1. Setting
Traders i = 1..N (N ≥ 2), securities k = 1..K, n = NK. T and C are convex+, G_T ⊆ G_C are their gradient spaces, P_T and P_C the orthogonal projections on them. Write e_k for the unit vectors and assume P_T e_k ≠ 0 for every k (no sure payoff). The potential is

F(r) = Σ_i T(θ_i − a_i r_i)/a_i + b C(Σ_i r_i / b).

A step (i,k) replaces r_i by r_i + δ e_k with F least in δ. All n steps are equally likely. Constants c, L, C_1, C_2, ... below do not depend on b.

**The equilibrium.** Let τ = (Σ θ_i/a_i)/(Σ 1/a_i) and r̄_i = (θ_i − τ)/a_i. Then Σ r̄_i = 0 and all θ_i − a_i r̄_i equal τ, so the clearing price is m = ∇T(τ). Assume m = ∇C(s̄) for some s̄.

**Two facts on convex+ functions f** with gradient space G and projection P. ∇f(x) depends only on Px. On the set |P(x − z)| ≤ 1 there are 0 < c ≤ L with
(1) |∇f(x) − ∇f(y)| ≤ L |P(x − y)| and ⟨∇f(x) − ∇f(y), x − y⟩ ≥ c |P(x − y)|².
(The Hessian is symmetric, non-negative, has range G, so it is positive on G; compactness.) Use one pair c, L for T near τ and C near s̄.

**One neighbourhood for all small b.** Let B_f(y; z) = f(y) − f(z) − ⟨∇f(z), y − z⟩ ≥ 0. The linear parts cancel, so F(r) = const + D(r) with

D(r) = Σ_i B_T(θ_i − a_i r_i; τ)/a_i + b B_C(Σ r_i/b; s̄).

By (1) and convexity along the ray from z, B_f(y; z) < c/2 implies |P(y − z)| < 1. So for small b, D(r) < bc/2 implies |P_T(θ_i − a_i r_i − τ)| < 1 for all i and |P_C(Σ r_i/b − s̄)| < 1. At r_i = r̄_i + b s̄/N we have D ≤ C_1 b², which is below bc/2 for small b. Hence every minimiser r* lies in U = {D < bc/2}, and in U the bounds (1) hold for all points in question. Steps never raise F, so they do not leave U.

## 2. The quantity
Put x = r − r*, z_i = P_T x_i, z̄ their mean, S = P_C Σ x_i, and

q(r) = Σ_i |z_i − z̄|² + ε|S|², ε > 0 fixed below, W² = Σ_i |z_i|² + |S|².

Since |Σ z_i| = |P_T Σ x_i| ≤ |S|, W² ≤ C_2 q. The first term is how differently the traders are away from their final holdings. It is the slow part.

**Proposition.** There are κ, b0 such that for b < b0 and r in U the mean of q after one step is at least (1 − κb) q(r).

## 3. Proof of the proposition
Let δ_ik be the amount bought in step (i,k), u = Σ r_i/b, u* the same for r*, m* the common price at r* (at a minimum ∇T(θ_i − a_i r*_i) = ∇C(u*) for every i). The step ends where

(2) ⟨∇C(u + δ_ik e_k/b) − m*, e_k⟩ = ⟨∇T(θ_i − a_i(r_i + δ_ik e_k)) − m*, e_k⟩, and the right side is at most L a_i (|z_i| + |δ_ik|).

(a) *Size.* By (1) the price of k moves by at least c|P_C e_k|²|δ_ik|/b. It is also at most the right side of (2) plus L|S|/b. For small b this gives |δ_ik| ≤ C_3 W.

(b) *All traders buy nearly the same.* Subtract (2) for i and j, same k: c|P_C e_k|²|δ_ik − δ_jk|/b ≤ C_4 W, so |δ_ik − δ_jk| ≤ C_5 b W.

(c) *A wrong price makes them buy.* From (2), |⟨∇C(u) − m*, e_k⟩| ≤ L|δ_ik|/b + C_4 W, and by (1) c|S|/b ≤ |∇C(u) − m*|. So for every i, |S|² ≤ C_6 (Σ_k δ_ik² + b²W²).

(d) *The sum.* The step (i,k) changes Σ|z_i − z̄|² by 2δ_ik⟨z_i − z̄, P_T e_k⟩ + δ_ik²|P_T e_k|²(1 − 1/N). For fixed k, Σ_i ⟨z_i − z̄, P_T e_k⟩ = 0, so δ_ik may be replaced by δ_ik − δ_1k in the first term, and by (b) the sum over i is at least −C_7 b W². The second term is at least p δ_ik² with p > 0, because no payoff is certain and N ≥ 2. With (c), summing over all n steps,

Σ q(new) ≥ n Σ_i |z_i − z̄|² + c_8|S|² − C_9 b W².

Choose ε = c_8/n. The right side is n q − C_9 b W² ≥ n(1 − κb) q. ∎

## 4. The theorem
In U, F(r) − F* ≥ c_b q(r) with c_b > 0 by (1), and q(r) > 0 when F(r) > F*. By the proposition and since U is not left, the mean of F after s steps from a state r in U with F(r) > F* exceeds F* by at least c_b q(r)(1 − κb)^s.

Let γ be an upper bound in the sense of Definition 6.1 and suppose γ < 1 − κb. Then there is a reachable state r' with mean error at most cγ^s after s steps. The mean error goes to 0, so some finite sequence of steps leads from r' to a state r in U; it has F(r) > F* because the problem is non-degenerate. That sequence, of length l, has probability n^{−l}, so the mean error from r after s steps is at most n^l cγ^{l+s}. For large s this is below c_b q(r)(1 − κb)^s, a contradiction. ∎

## 5. Why sure payoffs must be excluded
Two outcomes, ω = 0 or 1 equally likely for every trader; security 1 pays ω, securities 2 and 3 pay 0. Let C(u) = log(1 + e^{u_1}) + ½(u_2² + u_2u_3 + u_3²) + u_2 + 3u_3. Start from r = 0. Security 1 is at its right price and nobody trades it. The rest is b g(s/b) with g quadratic, and an exact step in one of securities 2 and 3 after a step in the other leaves 1/4 of the error. The next step is of the other kind with probability 1/3, so from the first trade of security 2 or 3 on the mean error is multiplied by 1/3 · 1/4 + 2/3 = 3/4 each round, for every b. The error is never exactly 0. So 1 − Θ(b) fails there, although G(T) ⊆ G(C).

## 6. Numerical check
`check_lyapunov.py`: for LMSR with random beliefs, the exact worst case over all states of (1 − mean ratio of q)/b settles to a constant as b goes from 0.1 to 0.0001 (for example 0.404, 0.467, 0.474, 0.475).
