# Fat tails with a single informed trader

Does a market with fat tails need several competing insiders?

*Who asked.* Umut Çetin and Henri Waelbroeck, Power laws in market microstructure, *Frontiers of Mathematical Finance* 2(1), 2023, pages 56 to 98. The words are those of the accepted version, page 28, Section 7.2; the preprint is [arXiv 2003.04425](https://arxiv.org/abs/2003.04425), where the condition is (5.31):

"Thus, we conjecture that (7.33) is a necessary condition for the existence of equilibrium when $M=\infty$."

Condition (7.33) asks that the number of insiders be greater than the slope that the mean of the value, given that it is above $v$, has for large $v$. For a tail index $\alpha$ this slope is $\alpha/(\alpha-1)$, which is above one. $M=\infty$ means that the value has no upper bound. The authors apply the conjecture to a single insider by name: with tail index $3$ it predicts no equilibrium.

*The answer.* As a general condition it is false. For every slope $c\gt 1$ there is a value with this slope for which the market has an equilibrium with one insider. For which fat-tailed values an equilibrium exists is still open.

*What it means for prices and markets.* Those who post prices in an order book lose to traders who know more. If very large surprises are not rare, a big order may mean a very large surprise, and prices must rise steeply behind the best quote. The conjecture says that a lone insider would then make prices impossible, and that only competition among insiders can keep the market open. The theorem shows that fat tails alone do not close the market. The book can be so steep far out that it pays the lone insider to trade amounts that match the price.

*An example with invented figures.* Let the slope be $1.5$, so the tail index is $3$, the case for which the authors predict no equilibrium. Measure orders in units of the usual order of the uninformed. In our equilibrium the insider orders more than $2$ units with chance $3.4$ percent and more than $4$ with $0.23$ percent; each further unit is $3.86$ times rarer. The cost of the last unit grows exponentially: far out, each further unit is about $57$ percent dearer than the one before. The two fit together, since $1.57$ to the third power is $3.86$, and this is the tail index $3$.

*The exact theorem.* The uninformed order $Z$ is normal with mean zero and any variance $\sigma^2\gt 0$, and does not depend on the value $V$. For every $c\gt 1$ there is a value $V$ that is symmetric, has a finite mean and no upper bound, with

$$
\lim_{v\to\infty}\frac{d}{dv}E[V\mid V\gt v]=c ,
$$

for which the market with one insider has an equilibrium in the sense of the paper: a price schedule $h$ that does not fall and is not constant, with $h(y)=E[V\mid X+Z\ge y]$ for $y\gt 0$ and the same with $\le$ for $y\lt 0$, and an order $X$ that depends on $V$ and is the best among all orders.

*What it does not say.* One value is built for each $c$. Nothing is proved for the Student and Pareto laws that the authors treat, or for more than one insider when there are too few of them for the condition. We do not say that the equilibrium is the only one. The formula that led the authors to the condition is derived for more than one insider and is not touched.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `single_insider_equilibrium` and `condition_7_33_not_necessary`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/cetin-waelbroeck/Main.lean`. No theorem of the paper is assumed. That the example meets the standing assumptions 3.1 and 5.1 of the paper is on paper only, and the figures of the example were computed apart from Lean.

*Known before.* The model and the conjecture are the work of the authors, on the basis of earlier work on order books with informed traders. Their argument supposes that the cost of the last unit grows like a power of the order. In our example it grows faster.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at arXiv, at later papers of the authors, at the one work that the citation records list, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the print of the journal. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
