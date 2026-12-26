# Luo and Schied, Remark 2.5: the equilibrium is unique

Source: X. Luo and A. Schied, *Nash equilibrium for risk-averse investors in a market impact game with transient price impact*, arXiv 1807.03813v2. Written by an AI, 26 December 2026. The result, for risk aversion γ > 0, is checked in `Main.lean`.

## Their conditions and ours

| Condition | Luo and Schied | Lean theorem |
|---|---|---|
| Agents | n, same risk aversion γ ≥ 0 | n, same risk aversion **γ > 0** |
| Trading times | 0 ≤ t₀ < … < t_N | the same |
| Decay kernel | G(\|x\|) strictly positive definite, G ≥ 0 | strictly positive definite, for distinct points; G ≥ 0 not needed |
| Extra cost | θ ≥ 0 | the same |
| Price without the agents | S₀ + σB, B a Brownian motion | the same; B has Gaussian increments independent of the past of the given filtration |
| Strategies | adapted, bounded, fixed total | the same, for every outcome |
| Costs | equation (4) | the same |
| Equilibrium | Definition 2.2(b): the others' strategies are held fixed | the same |
| "Unique" | – | equal to (10) with probability one |

- *Filtration.* The paper asks for a Brownian motion and a martingale on a filtered space. By Lévy's theorem that gives increments independent of the past, so our condition is not stronger. The filtration may hold more than the price, so private random draws are covered.
- *The case γ = 0* (risk-neutral) is not in the Lean theorem. The same argument works on paper and is simpler. Uniqueness for n = 2 is known from Schied and Zhang (2019), and Campbell and Nutz (arXiv 2503.08833, Theorem 5.1) have a general result for expected costs; whether it includes this exact game was not checked.
- *Not covered:* equilibria in feedback strategies, where the others react to a deviation. That is a different game (Ohnishi and Shimoshimizu, arXiv 2405.07184).

## The theorem

Let γ > 0, θ ≥ 0, σ > 0, and let G be strictly positive definite. Then

1. the strategies (10), ξᵢ = X̄ v + (Xᵢ − X̄) w, are a Nash equilibrium for CARA utility among adapted strategies;
2. in every such equilibrium, each trade equals the one in (10) with probability one.

Part 1 is Theorem 2.4 of Luo and Schied. Part 2 is the answer to Remark 2.5.

## The proof

**Notation.** ξ_{i,l} is what agent i sells at time t_l. Γ̃ is the matrix (7), and B(x,y) = xᵀΓ̃y. Since Γ̃ + Γ̃ᵀ = Γ^{0,0}, we have 2B(x,x) = xᵀΓ^{0,0}x > 0 for x ≠ 0. The direction e_m sells one share more at t_m and one less at t_N.

**Step 1. Costs.** The costs of agent i are B(ξᵢ, Σⱼξⱼ) + θ|ξᵢ|² − Σ_l S⁰(t_l) ξ_{i,l}.

**Step 2. Certainty equivalent.** Suppose all trades of all agents are known at time t_k. The price increments after t_k are Gaussian and independent of what is known then. Taking them out one at a time gives E exp(γ·cost) = E exp(γ M_k), where
M_k = B(ξᵢ, Σⱼξⱼ) + θ|ξᵢ|² − Σ_l S⁰(t_{min(l,k)}) ξ_{i,l} + (γσ²/2) Σ_{j≥k} (t_{j+1} − t_j) r_j²,
and r_j is what agent i still has to sell after t_j.

**Step 3. One deviation.** Let m ≥ k. Agent i adds s·e_m, where s is bounded and known at t_k. This is admissible, because the changed trades come at t_k or later. The price term does not change, because the stopped price is the same at m and at N. So M_k changes by s·g + s²·c, where g is the derivative of M_k in the direction e_m, and c ≥ 0 is a constant.

**Step 4. First-order condition.** Take s = −a·g/(1+|g|) with a small constant a > 0. Then M_k falls wherever g ≠ 0. In equilibrium the mean of exp(γM_k) cannot fall. So g = 0 with probability one, for every agent i and every m ≥ k.

**Step 5. The system has one solution.** Fix the trades before t_k and the totals. Let δ be the difference of two solutions of all the conditions g = 0. Each δᵢ is zero before k and has total zero, so it is a combination of the e_m with m ≥ k. Put it in as the direction and sum over i:
B(Σδⱼ, Σδⱼ) + Σᵢ [ B(δᵢ,δᵢ) + 2θ|δᵢ|² + γσ² Σ_{j≥k}(t_{j+1}−t_j) r_j(δᵢ)² ] = 0.
No term is negative, and B(δᵢ,δᵢ) > 0 unless δᵢ = 0. So δ = 0.

**Step 6. Backward in time.** By Step 5, all trades are a fixed linear function of the totals and the trades before t_k. So if all trades are known at t_k, they are already known at t_{k−1}. This holds at k = N, because strategies are adapted. Going back, all trades are known at t₀. Step 5 with k = 0 leaves no earlier trades: the trades depend on the positions Xᵢ only. So they are numbers, the same in every equilibrium.

**Step 7. Existence and formula (10).** The strategies (10) solve the system at k = 0. For any adapted strategy, γ·cost is γM₀ plus the exponent of an exponential martingale, whose mean does not depend on the strategy. M₀ is convex along each agent's own strategy, so the solution of the system is best for each agent. ∎

**Why it was open.** Against deterministic opponents the best reply is known to be deterministic. The open case was several agents who all react to the price. Step 6 excludes it: the last trades cannot react to the last piece of news, then the ones before cannot either, and so on.

## Lean

- File: `Main.lean`, Lean 4.36.0 with Mathlib v4.36.0. Main theorem: `LS.luo_schied_unique`.
- No `sorry`. Axioms used: `propext`, `Classical.choice`, `Quot.sound`, the three standard ones.
- `LS.isBM_of_isPreBrownianReal` shows that a measurable Brownian motion in Mathlib's sense, with its own filtration, meets our condition on B. The existence of such a process is not proved in the file.
