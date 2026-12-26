# Remark 20 of Bichuch and Feinstein is false

**Result.** A counterexample: a scale invariant AMM satisfying (UfB), (QC), (I+), (SC), with fee
γ = 1/2, whose divergence loss is positive at one price below P(a,b) and negative at a lower price.
Hence no threshold p_* has both Δ < 0 on (p_*, P(a,b)) and Δ > 0 below p_*.

## The AMM

u(x,y) = log x + ∫_1^{y/x} ds/(s + g(s)) for x, y > 0, and −∞ on the boundary, where
g(r) = 1000 r/(10000 r + 1) + 10 r^8.

The pricing oracle is P(x,y) = u_A/u_B = g(y/x). g is smooth, strictly increasing, g(0) = 0,
g(r)/r → 1000 as r → 0 and g(r)/r → ∞ as r → ∞.

* (SI): u(tx,ty) = log t + u(x,y).
* (UfB): by definition on the boundary, finite inside.
* (QC): e^u = x ψ(y/x) with ψ' = ψ/(r+g), ψ'' = −ψ g'/(r+g)^2 ≤ 0, so e^u is concave.
* (I+): with r = y/x, k = g/r: u_A = k/(x(1+k)), u_B = 1/(y(1+k)); read off the eight limits.
* (SC): with D = x(r+g): u_AA = −(r²g'+g²)/D², u_AB = (r g' − g)/D², u_BB = −(1+g')/D².
  The two inequalities reduce to 0 ≤ r g'(r+g) and 0 ≤ g'(r+g).

## The swap

Take the pool (a+α, b+β) = (1,1), i.e. a = b = α = β = 1/2. Write c = 1 − γ and r = (1−y)/(1+x).
Equation (5.1) is y' = c g(r), so dr/dx = −(r + c g(r))/(1+x). Hence, with
T(r) = ∫_r^1 ds/(s + c g(s)), the swap that moves the ratio from 1 to r has 1 + x = e^{T(r)}.
T decreases from ∞ to 0 on (0,1], which gives existence; uniqueness holds because g is increasing.

## The sign of the divergence loss

Δ = (y − p x)/2 with p = g(r). Since y = 1 − r(1+x), this is
Δ > 0  ⇔  e^{T(r)} < (1+g(r))/(r+g(r)).

Because g is increasing, on [s_i, s_{i+1}] the integral ∫ ds/(s + g/2) lies between
log((s_{i+1}+h)/(s_i+h)) for h = g(s_{i+1})/2 and for h = g(s_i)/2. Exact rational arithmetic:

| r | cut points | bound on e^{T(r)} | (1+g)/(r+g) | Δ |
|---|---|---|---|---|
| 1/2 | .5 .6 .7 .8 .9 1 | ≤ 1.602 | ≈ 1.782 | > 0 |
| 1/100 | .01 .3 .45 .5 .6 .7 .8 .9 1 | ≥ 12.92 | ≈ 10.08 | < 0 |

Prices: p_B = g(1/100) < p_A = g(1/2) < g(1) = P(a,b). ∎

## Why

The sign of the slope of F(r) = log((1+g)/(r+g)) − T(r) is that of c-fee gain γg/(r+c g) minus
g'(1−r)/(1+g). A steep rise of g makes Δ positive; a long nearly flat stretch of g then lets the
collected fees win again and Δ returns below zero.

## Lean

`Main.lean`: `BF.remark20_false`, `BF.divergence_loss_changes_sign_twice`, `BF.P_is_oracle`
(P equals Y'(0) of the fee-free swap of Definition 3.3). `BF.Admissible` lists the assumptions.
Lean 4.36.0 with Mathlib accepts it; axioms: propext, Classical.choice, Quot.sound.
