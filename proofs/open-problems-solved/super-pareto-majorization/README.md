# More even shares are not always riskier, even for the heaviest losses

With losses so heavy that spreading makes things worse, does more even spreading always make them worse still?

*Who asked.* Yuyu Chen, Paul Embrechts and Ruodu Wang, An unexpected stochastic dominance: Pareto distributions, dependence, and diversification, [arXiv 2208.08471](https://arxiv.org/abs/2208.08471), version 4 of 13 March 2024, page 12 (published in *Operations Research*). Remark 4 asks whether for independent super-Pareto losses

$$
\sum\eta_iX_i\le_{st}\sum\theta_iX_i
$$

holds whenever the weights $\theta$ are more even than the weights $\eta$, and says: "This question seems to be beyond the current techniques." Section 3, on the same page, says: "Some technical questions remain open and are discussed in Remark 4."

The sign $\le_{st}$ means that the right side passes every level at least as often as the left one. More even means below in the majorization order.

*The answer.* No. There is a super-Pareto loss for which the weights $1/2,1/2$ pass the level $3$ less often than the weights $1/10,9/10$.

*What it means for prices and markets.* Spreading a risk over many contracts is the first rule of insurance. For losses so heavy that their mean is infinite, as has been suggested for some catastrophes, the authors showed that the rule turns around: a portfolio passes every level at least as often as a single loss. One would then expect that the more evenly the risk is spread, the worse. The theorem says that this step cannot be taken for all such losses. If losses jump up once they pass a certain size, a small share in many of them can be enough to pass a level, while equal shares pass it a little less often. So whoever sets shares under such losses must know more about them than that their mean is infinite.

*An example with invented figures.* Losses are in millions. A loss of basic size $y$ happens so that sizes above $y$ have the chance $1/y$ for every $y\ge 1$. Above $5$, each further million costs $32$ million, so the loss is $y+31\max(y-5,0)$. There are two such losses, independent of each other. A share of all of one loss passes $3$ million with a chance of $33.3$ percent. Half of each passes it with $42.3$ percent. One tenth of one and nine tenths of the other pass it with $45.0$ percent. So any spreading is worse than none, as the authors proved, but equal shares are here better than unequal ones.

*The exact theorem.* A super-Pareto loss is $f(Y)$ with $P(Y\gt y)=1/y$ for $y\ge 1$ and $f$ increasing, convex and not constant. Let $f(y)=y+31\max(y-5,0)$, and let $X_1,X_2$ be independent losses of this kind. Then

$$
P\left(\frac{X_1}{2}+\frac{X_2}{2}\gt 3\right)\lt P\left(\frac{X_1}{10}+\frac{9X_2}{10}\gt 3\right),
$$

although $(1/2,1/2)$ is below $(1/10,9/10)$ in the majorization order.

*What it does not say.* Theorem 1 of the authors, one loss against a portfolio, stands. For Pareto losses themselves with infinite mean, more even shares are always riskier; that is proved. For which super-Pareto losses this holds is not answered. For more than two losses the answer is also no, with weight $0$ on the others; this step is on paper.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `SuperPareto.remark4_false` and `SuperPareto.majorization_fails`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/super-pareto-majorization/Main.lean`. The percentages of the example were computed apart from Lean.

*Known before.* The question for Pareto losses was answered by Chen, Hu, Wang and Zou ([arXiv 2404.18467](https://arxiv.org/abs/2404.18467)), and for a further class by Chen, Hu, Shneer and Zou ([arXiv 2505.01739](https://arxiv.org/abs/2505.01739)): there more even shares are always riskier. Our loss is in neither class.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions on arXiv, at 19 works that are listed as citing the article, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. The text of the journal was not opened, so we do not know whether Remark 4 was changed there. OpenAlex was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
