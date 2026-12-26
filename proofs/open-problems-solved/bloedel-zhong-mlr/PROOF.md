# Proof: the MLR cost is the only cost that is sequentially learning-proof and prior invariant

Written by an AI, 26 December 2026. The same proof is checked in `Main.lean`.

**Setting** (Bloedel and Zhong 2025). Θ is finite. A random posterior π is a probability measure on beliefs, with mean p_π (the prior). A cost C gives each random posterior a number in [0, ∞], and 0 to those that teach nothing. Ψ(C)(π) is the least cost of a two-step strategy that gives at least as much information as π; C is SLP if Ψ(C) = C. C is prior invariant if an experiment σ costs the same at any two priors with the same support. MLR(π) = E_π[1 − min_{θ ∈ supp p} q(θ)/p(θ)].

**Theorem.** (a) Let C have rich domain (finite exactly for learning nothing and for random posteriors supported in the full-support beliefs), be SLP, prior invariant and not zero everywhere on its domain. Then there is γ in (0, ∞) with C = γ·MLR on the domain of C. (b) If C is finite everywhere, SLP, prior invariant and not zero on all random posteriors with full-support prior, then C = γ·MLR for all random posteriors with full-support prior.

What SLP gives: C is monotone in information, and C(whole) ≤ C(first step) + Σ_j P(j)·C(second step after j).

**Step 1: C(ρ)·MLR(σ) ≤ C(σ) for every σ and ρ in the class.** Put the signals of σ into cells S_j, one for each state j: the signals at which state j has the smallest likelihood ratio (ties broken by a measurable choice). Let a_θj = σ_θ(S_j). Then a_jj = min_θ a_θj, and MLR(σ) = 1 − Σ_j a_jj.
For a set K of cells let L_K be the experiment: learn the cell j; if j is in K, run ρ as well. Then
- L_∅ is a garbling of σ, so C(L_∅) ≤ C(σ);
- L_Θ reveals at least as much as ρ, so C(ρ) ≤ C(L_Θ);
- for j not in K and every full-support prior p: C(L_{K∪j}) ≤ C(L_K) + P_p(S_j)·C(ρ run after cell j).

By prior invariance none of the three costs in the last line depends on p, while the probability P_p(S_j) does. Let p tend to certainty of j: P_p(S_j) tends to a_jj. So C(L_{K∪j}) ≤ C(L_K) + a_jj·C(ρ). (If a_jj > 0, the posterior after cell j has full support, so the run of ρ costs C(ρ). If a_jj = 0 the term vanishes, as the cost of that run is finite.) Adding the cells one by one, C(ρ) ≤ C(σ) + (1 − MLR(σ))·C(ρ). As C(ρ) is finite, Step 1 follows.

**Step 2: C(σ) ≤ γ·MLR(σ) with γ = sup C over the class.** γ is finite by Step 1, used with one σ of positive finite cost; such a σ has MLR(σ) > 0, since MLR(σ) = 0 means that nothing is learned. Let M = 1 − MLR(σ) be the mass of the smallest likelihoods and 0 < δ ≤ 1. Take out of every σ_θ the common part (1 − δ)·min_θ' σ_θ'. So σ can be produced thus: with probability (1 − δ)M, whatever the state, a signal that says nothing; otherwise the normalised rest, an experiment ρ' in the class (its likelihoods stay away from zero because of δ). The first step says nothing about the state and is free. So C(σ) ≤ (1 − (1 − δ)M)·C(ρ') ≤ (MLR(σ) + δ)·γ. Let δ tend to 0.

**End.** Step 1 with the supremum over ρ gives γ·MLR(σ) ≤ C(σ), and Step 2 the converse. Learning nothing costs 0 on both sides. ∎

**Why it holds, in words.** Prior invariance prices a second step without regard to beliefs, but how often the second step is needed is counted with the beliefs. At a prior that is nearly sure of state j, a cell that is unlikely in state j is almost never reached, so whatever follows it is almost free. Used for each cell in turn, this makes everything cost at most what is left after the smallest likelihoods.

**What is used of others.** The framework, the MLR cost and the fact that it has both properties are Bloedel and Zhong's (Definition 11, Theorem 5(iii)). So is the idea that SLP costs are linear in the probability of an experiment (Lemma A.2, for their Theorem 2, dilution linearity), of which Step 2 is a use; the Poisson strategy with free disposal in their Example 2 gives the bound of Step 2 for total variation. Their Corollary 6 (experiments that reveal a non-trivial partition all cost the same) is the case of Step 1 in which MLR(σ) = 1.

**Limits.** The domain matters: without a condition on it there are degenerate costs, such as ∞ for everything that is not trivial. In (b) nothing is said of priors with smaller support, where the constant may differ from support to support; the paper's footnote 48 calls this an artifact of the approach. Θ is finite, as in the paper.
