# A finite test for the best patterns of disagreement between two experts

Which ways of disagreeing make two experts as informative as they can be?

*Who asked.* Xienan Cheng and Tilman Börgers, Diversity, Disagreement, and Information Aggregation, [arXiv 2612.06946](https://arxiv.org/abs/2612.06946), version 1 of 4 December 2026, Section 7, page 25:

"Several questions remain open. First, within the two-state, two-realization setting, a complete characterization of strictly Blackwell undominated joint distributions for general asymmetric parameter values is still missing: Proposition 5 gives a complete characterization in the symmetric case, while Propositions 6 and 7 provide partial characterizations for asymmetric cases."

The state is good or bad. Each of two experts sees a good or a bad signal. The chance that the first expert is right is $\alpha_g$ in the good state and $\alpha_b$ in the bad one, and $\beta_g$ and $\beta_b$ for the second. These four accuracies are given. What is not given is how the errors of the two go together. That is described by $d_g$ and $d_b$, the chances in the good and in the bad state that the first is right and the second is wrong. A larger number means more disagreement. One joint distribution strictly dominates another if it is at least as good in every decision problem and better in some.

*The answer.* We give an exact finite test for all accuracies. An undominated distribution lies on the edge of the rectangle of possible pairs $(d_g,d_b)$, and it is enough to compare it with two corners: those where disagreement is largest in one state and smallest in the other. Each comparison is a short list of inequalities. For the two remaining corners the condition is a few linear inequalities in the accuracies.

*What it means for prices and markets.* An investor who asks two analysts often looks for two good ones. How their errors go together counts too. The result says that the best pairs are always at an extreme: in at least one state they disagree as much or as little as their accuracies allow. Two analysts whose errors are independent are never such a pair, so some other pattern with the same accuracies serves every decision at least as well. If neither analyst is strictly better than the other in both states, every undominated pattern has the largest possible disagreement in at least one state. This compares patterns of information. It does not say how to find such analysts.

*An example with invented figures.* A bank asks two analysts about a loan that is good or bad with equal chances. The first is right with a chance of $80$ percent in both states, the second with $70$ percent. Then $d_g$ and $d_b$ can each lie between $0.1$ and $0.3$. The loan earns $1000$ euros if it is good and loses $9000$ if it is bad. If the errors are independent, $d_g=d_b=0.24$. Both then say "good" with a chance of $56$ percent for a good loan and $6$ percent for a bad one, and lending on two good signals earns $10$ euros in the mean. If they disagree as much as possible, $d_g=d_b=0.3$, they never both say "good" about a bad loan. Lending on two good signals then earns $250$ euros in the mean. The test shows that this pattern is undominated, and it is better than the independent one for every decision, not only for this loan. The least disagreement, $d_g=d_b=0.1$, is dominated too.

*The exact theorem.* The accuracies lie strictly between $0$ and $1$, with $\alpha_g+\alpha_b\gt1$ and $\beta_g+\beta_b\gt1$. The possible pairs are

$$
\max(0,\alpha_g-\beta_g)\le d_g\le\min(\alpha_g,1-\beta_g),\qquad\max(0,\alpha_b-\beta_b)\le d_b\le\min(\alpha_b,1-\beta_b).
$$

Let $HL$ be the corner with the largest $d_g$ and the smallest $d_b$, and $LH$ the one with the smallest $d_g$ and the largest $d_b$. A pair is strictly Blackwell undominated if and only if it lies on the edge of the rectangle and neither $HL$ nor $LH$ strictly dominates it. Whether one of these two corners dominates a pair is decided by finitely many inequalities.

The corner with the largest $d_g$ and $d_b$ is undominated exactly if two conditions hold. The first is $\alpha_g+2\beta_g\gt2$ if $\alpha_b\gt\beta_b$, $2\alpha_g+\beta_g\gt2$ if $\alpha_b\lt\beta_b$, and $\alpha_g+\beta_g\gt\frac{3}{2}$ if they are equal. The second is the same with the two states exchanged. The corner with the smallest $d_g$ and $d_b$ has a similar list, which is in the proof.

*What it does not say.* This is the first of the open questions in that section. More than two states, signals or experts are not treated. The result is an exact test and not one formula for the whole set. On the open edges the set can be written with intervals; that part is on paper and not in Lean.

*Lean.* The main file is [Main.lean](Main.lean), and the theorems to read are `main_theorem_decision` and `main_theorem_decision_explicit`. The conditions for the other two corners are in [Corners.lean](Corners.lean), theorems `HH_undom_iff`, `LL_undom_iff` and `undom_top_or_right`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/two-experts-undominated/Main.lean`. The order is the one of the paper, over all finite decision problems. The second file uses the first, so the first has to be compiled before it.

*Known before.* The model, the question and the Propositions 5, 6 and 7 for special cases are the work of Cheng and Börgers. The test agrees with all three. A draft of theirs of July 2024 has another special case, its Proposition 10: if all accuracies are above one half and one expert is more accurate in both states, the least disagreement in both states is dominated by the largest. That two experiments on two states can be compared by simple threshold decisions is classical and goes back to Blackwell.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, which has only one version, at the draft of 2024, at other works of the authors, at the one work that Semantic Scholar lists as citing the paper, at OpenCitations, which lists none, at near work on combining experts, at Crossref, arXiv and Zenodo, and at the web by topic and authors. We found no earlier solution. Not opened: the full texts of Clemen and Winkler (1985) and of Rajan and Sarath (1997), which the paper cites. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
