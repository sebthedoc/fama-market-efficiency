# Paying for information, whatever people believe

Can people be paid by the information their answers carry, whatever they believe?

*Who asked.* Jakša Cvitanić, Dražen Prelec, Sonja Radas and Hrvoje Šikić, Smooth Truth Serum Mechanisms: Two-Player Characterization, Equilibrium Non-Domination, and Information Sensitivity, [arXiv 2611.38434](https://arxiv.org/abs/2611.38434), version 1 of 28 November 2026, page 19, Section 7:

"It is also unknown whether the information-gain interim payoffs of Example 6.1 can be implemented on the full $D_+$ domain without restricting beliefs and reports away from the boundary."

Remark 6.2 on page 18 says the same. The sentence before it asks another question: "Whether one mechanism can deliver the prescribed payments and also protect honesty against more profitable equilibria remains open."

*The answer, for the first quotation.* They cannot. The question of the second quotation is not answered here and stays open.

*What it means for prices and markets.* Some answers cannot be checked: whether a hotel was clean, whether a loan officer had doubts, whether a user liked a product. One can still pay for them by asking two people and comparing. Each answers yes or no and says how likely the other is to say yes. A natural wish is to pay each person, on average, for how much their answer tells about the other's. The authors do this for beliefs that keep some distance from certainty. The theorem says that this distance cannot be dropped, whatever the payment rule. If someone who said no would think a yes from the other almost impossible, the payment wished for grows without bound, but honesty puts a fixed limit on it.

*An example with invented figures.* Take somebody who, after a yes of their own, gives the other's yes a chance of one half. After a no they would give it the chance $y$. Let $A$ be the reward when both say yes and both report one half. The rule has to fix $A$ in advance, without knowing $y$. For $A=1$ it already fails at $y=0.03$. For $A=10$ it holds out longer but fails at $y=0.000005$. For every $A$ there is such a $y$.

*The exact theorem.* Each of two people says yes or no and reports a chance $z$ in $(0,1)$ that the other says yes. The honest chance is $x$ after a yes and $y$ after a no, with $0\lt y\lt x\lt 1$. The rewards are any four real functions of the two reports, which do not depend on $x$ and $y$; they need not be continuous or bounded. It is not possible that honesty is an equilibrium for all such $x$ and $y$ and that honest people expect

$$
V_1=x\log\frac{x}{y}+\log(1-x+y),\qquad V_0=(1-y)\log\frac{1-y}{1-x}+\log(1-x+y)
$$

after a yes and after a no. These are the payments of Example 6.1. Rewards that differ between the two people, or another base of the logarithm, change nothing.

*What it does not say.* It says nothing about other payments than these. The first of the two questions in the same passage is open.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `no_full_domain_implementation_example_6_1`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/cvitanic-prelec-radas-sikic-end-characterization/Main.lean`. It uses only two consequences of honesty being an equilibrium, so what it excludes is more than what was asked.

*Known before.* The model, the payments and the rule for restricted beliefs are the work of the authors. The inequality at the centre of the proof is their Proposition 6.5, whose proof also works without the restriction. Our addition is to let $y$ go to zero in it.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at arXiv (there is one version), at Zenodo, at the works that the paper cites on the topic, and at the web by title, authors and topic. We found no earlier solution. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
