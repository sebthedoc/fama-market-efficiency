# NUPBR and NLABP in the robust sense do not give a consistent local martingale system

State: proof on paper by the Lead of Chapter 6, 26 December 2026. Not read by anybody else, not in Lean.
Question: Bayraktar and Yu, erratum, arXiv 1312.3917v7 (15 September 2025), pp. 1 to 3: does (1) ⇒ (2) of their Theorem 2.8 hold? Definitions from arXiv 1312.3917v6, section 2, pp. 2 to 6; the erratum repeats Definitions 1 and 2 with the same words.

**Answer: no.** There is a market with one stock, constant cost and a price path without randomness that satisfies (1) and has no CLMS, so no SCLMS.

## The market
T = 3. N is a random variable with P(N = k) = 2^{-k}, k = 1, 2, .... F_t is trivial for t < 1 and F_t = σ(N) for 1 ≤ t ≤ 3. (Right-continuous; every set of probability zero is empty.)
S = 1 on [0, 1), S = 2 on [1, 2), S = 4 on [2, 3]. λ = 1/2.
So [bid, ask] is [1/2, 3/2], then [1, 3], then [2, 6].
In words: whoever buys at the start pays 3/2, is under water between times 1 and 2 (bid 1), and sells at 2 at the end. N has no influence on the price; it only becomes known at time 1.

## (1) holds
Take S' = S and λ' = 2/5. The spreads are [3/5, 7/5], [6/5, 14/5], [12/5, 28/5]. Both gaps in Definition 2.5 equal S_t/10 ≥ 1/10.

*Two bounds.* Let (φ⁰, φ¹) be x-admissible for (S', λ'), h = φ¹_1 the stock position at time 1. As φ¹ is predictable, h is F_{1−}-measurable, so it is a number. Let D be a path that is constant on [0, 1) and on [1, t] and lies in the spread up to time t (at time 1 also D_{1−} lies in the spread of S_{1−}). By (2.1), purchases are paid at least at D and sales bring at most D, so φ⁰_t + ∫_0^t D dφ¹ ≤ 0, with left jumps at the left limits and right jumps at the value, as in (2.1). Integration by parts gives, for t ≥ 1,
 V_t^{liq,x} ≤ x + φ⁰_t + φ¹_t D_t ≤ x + h (D_t − D_0). (*)

*NUPBR.* With D = 27/20, then 13/5 (inside all three spreads): V_T^{liq,x} ≤ x + (5/4) h. With D = 27/20, then 6/5, up to time t = 1: 0 ≤ V_1^{liq,x} ≤ x − (3/20) h, so h ≤ 20x/3. Hence V_T^{liq,1} ≤ 28/3 for every 1-admissible strategy.

*NLABP.* Let τ_n = 3 on {N ≤ n} and τ_n = 1 on {N > n}. These are stopping times, since {N > n} ∈ F_1; they increase, and P(τ_n = T) = 1 − 2^{-n} → 1, and for every ω they equal T from some n on. Let (φ⁰, φ¹) ∈ A(λ') (bounded or not) have V_{τ_n}^{liq,0} ≥ 0 a.s. On {N > n}, (*) with D = 27/20, then 5/4, t = 1, gives 0 ≤ −h/10, so h ≤ 0. On {N ≤ n}, (*) with D = 27/20, then 13/5, t = 3, gives 0 ≤ (5/4) h, so h ≥ 0. Both events have positive probability, so h = 0, and then V_{τ_n}^{liq,0} ≤ 0. So there is no arbitrage at τ_n.

## (2) fails
Let (S̃, Z) be a CLMS for (S, λ), and σ_m ↑ T, P(σ_m = T) → 1, stopping times that make Z and S̃Z martingales.
1. For t < 1, P(σ_m ≤ t) is 0 or 1. If P(σ_m < 1) > 0, then σ_m ≤ t a.s. for some t < 1, which is impossible for large m. So σ_m ≥ 1 a.s. for large m, and Z_{1∧σ_m} = Z_1. Hence E[Z_1] = Z_0 = 1 and E[S̃_1 Z_1] = S̃_0 ≤ 3/2.
2. Z_{2∧σ_m} is F_2 = F_1-measurable, so Z_{2∧σ_m} = E[Z_{2∧σ_m} | F_1] = Z_{1∧σ_m}. Letting m grow, Z_2 = Z_1, and likewise S̃_2 Z_2 = S̃_1 Z_1. So S̃_1 = S̃_2 ≥ 2, the bid at time 2.
3. E[S̃_1 Z_1] ≥ 2 E[Z_1] = 2 > 3/2. Contradiction. ∎

## Remarks
- There is an open arbitrage at T: buy one share at time 0, sell at time 2, gain 1/2 for sure, with a bounded position. Definition 2.3 does not see it, since it asks only for some sequence τ_n, and that sequence may stop on a small event while the position is under water. Without costs this cannot happen in the same way, as there value under water is lost value; with costs the liquidation value falls short although nothing is lost.
- The reading of τ_n ↑ T does not matter: our τ_n are stationary (equal to T from some n on), the strictest reading.
- The bound M plays no part: no arbitrage at τ_n exists even with unbounded positions. So the gap is not only in the two steps of the proof that the erratum names; no other proof of the same statement can exist.
- Ω has to be infinite here: on a finite Ω the times τ_n equal T for large n.
- We do not say which condition should take the place of NLABP.
