# When private reasons to hold an asset are strong enough for trade

When do large traders with private reasons to hold an asset trade?

*Who asked.* Albert S. Kyle, Anna A. Obizhaeva and Yajun Wang, Smooth Trading with Overconfidence and Market Power, *Review of Economic Studies* 85(1), 2018, pages 611 to 662, Supplementary Appendix C, page C-14:

"Conjecture 2. Existence Condition. An equilibrium with trade exists if and only if $k^2 \gt \frac{N}{N-2}$, (C44)"

On page C-15 they write: "Although we have not been able to prove analytically the conditions under which equilibrium exists, extensive numerical analysis supports the following intuitive argument."

*The answer.* The conjecture is right, with two conditions to name. "Only if" is for equilibria whose value function has the form (C39), which the authors assume. And a trader may choose among all plans that keep to the budget rule (A20) of the main model, with the private value counted in wealth. This form of the rule is ours, since Appendix C prints none, and without some rule no plan is best.

*What it means for prices and markets.* This goes with Conjecture 1 of the same paper, also on this page. There, traders trade because each trusts their own news more than others do. Here they agree on how good everybody's news is, and trade because each has private reasons to hold the asset, such as a tax advantage, a hedge or a mandate. All $N$ traders are large and pay for their own effect on the price. The private reasons hide the news in each order, so that the others cannot simply read it off. The theorem says how strong these reasons must be before trade is worth it.

*An example with invented figures.* The number $k$ says how much of an order comes from private reasons, compared with news. With three traders $k^2$ must be above $3$, with four above $2$, with ten above $1.25$. In the terms of the model, let $\pi_J$ be the weight of the private reasons in what a share is worth to a trader, and set all other parameters to one. Then trade needs $\pi_J$ above $0.84$ with three traders, above $0.73$ with four, and above $0.75$ with ten. So more traders do not always make trade more likely: they also bring more news.

*The exact theorem.* Let $N\ge 3$ and let all parameters be above zero. In every such market exactly one $k\gt 0$ satisfies the equation (C71) of the paper. With it, the five equations (C65) to (C69) have a solution with

$$
\gamma_P\gt 0,\qquad \gamma_S\gt 0,\qquad \psi_{nn}\le 0
$$

if and only if $k^2\gt N/(N-2)$. This is the same as $\pi_J$ above the bound that the paper gives in (C45) and (C46). At such a solution no plan that keeps to the budget rule is better for a trader than the plan of the paper.

*The third condition.* The paper's Theorem 7 names only the first two. They are not enough: with them alone the equations have a solution in every market. The further solutions have $\psi_{nn}\gt 0$ and are no equilibria, since a trader who holds nothing would then rather never trade. The authors take $\psi_{nn}\lt 0$ themselves when they compute examples (page C-23).

*What it does not say.* Equilibrium means one with trade, since not trading at all is always an equilibrium.

*Lean.* The files are [Main.lean](Main.lean), with the theorems `conjecture2`, `conjecture2_exogenous`, `exists_unique_k` and `signs_alone_never_suffice`, [Growth.lean](Growth.lean), with a bound on how fast the state grows, and [Comparison.lean](Comparison.lean), with the theorem `KOWV.plan_of_paper_is_best`, which serves both conjectures. Lean checks that the paper's equations have a solution of the needed kind exactly under the stated condition, and that at such a solution no other plan does better. For the second step it takes as given the paper's filtering and Bellman equation and standard facts of stochastic calculus about the model's own processes (Girsanov's theorem and linear stochastic equations); these, and that the paper's plan keeps the budget rule, are proved or cited on paper. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/kow-private-values/Main.lean`. The same command with the other names runs the other files.

*Known before.* The model, the equations and the conjecture are the work of the authors. In Trading in Crowded Markets (*Journal of Financial and Quantitative Analysis*, 2025, Theorem B.1) they prove for a model with one period that the same condition is sufficient. Du and Zhu (*Review of Economic Studies*, 2017) have a condition of this kind for another model in discrete time.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the works that cite the paper (75 records in OpenCitations and 73 in Semantic Scholar, most of them by title only), at later papers of the authors, at work on auctions with private values and large traders, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. OpenAlex and Google Scholar were not used for this question.

*The proof.* It is written out for people in two parts: [PROOF.md](PROOF.md) for the equations, and [VERIFICATION.md](VERIFICATION.md) for the step from the equations to the market. AI sessions that had no part in the solution held the formal statements against the printed words and followed the second part step by step. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
