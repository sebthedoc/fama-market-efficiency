# Two forecasts scored together

Which forecasts can be rewarded together and not only one by one?

*Who asked.* Rafael Frongillo and Ian A. Kash, Vector-Valued Property Elicitation, COLT 2015, *JMLR Workshop and Conference Proceedings* 40, pages 1 to 18. The problem is Conjecture 14 on page 8:

"Let $\Gamma(p) = [\gamma_1(p), \ldots, \gamma_k(p)]$ where each $\gamma_i : \mathcal{P} \to \mathbb{R}$ is elicitable. There exist totally nonseparable differentiable scores eliciting $\Gamma$ if and only if each $\gamma_i$ is a link of a ratio of expectations with the same denominator; that is, there exists $b : \Omega \to \mathbb{R}$ such that for each $i$ there exist $\phi_i : \Omega \to \mathbb{R}$ and invertible $\psi_i : \mathbb{R} \to \mathbb{R}$ such that $\gamma_i(p) = \psi_i^{-1}(\mathbb{E}_p[\phi_i]/\mathbb{E}_p[b])$."

*The answer.* "Only if" is false. We give two figures that can each be asked for honestly, and one joint score for both that does not split into two. One of the two figures is not of the form named, with any denominator. "If" is the authors' own result.

*What it means for prices and markets.* A bank, a weather service or a prediction market pays forecasters by a score, chosen so that the honest forecast earns the most on average. Often several figures are asked for at once, say a mean and a chance. One can always pay for each figure by its own score and add up. A joint score does more: what an error in one figure costs can depend on the other. Such scores were known for ratios of averages that share a denominator, and the conjecture says that there are no others. The example shows that there are, so the choice of figures that can be asked for in this way is wider.

*An example with invented figures.* A forecaster gives the chances of three outcomes, $0.5$, $0.4375$ and $0.0625$. The second figure asked for is the chance of the first outcome, $0.5$. The first figure is a number $x$ that solves $x^2+(1+0.5)x=0.4375$, so $x=0.25$. With the score below, the honest report earns $1.3125$ on average. The report $(0.25,0.4)$ earns $0.0325$ less, and the report $(0.35,0.5)$ earns $0.0620$ less. If the score were a sum of two, both errors together would cost $0.0945$. They cost $0.0745$.

*The exact theorem.* The outcomes are $0$, $1$ and $2$ with chances $p_0$, $p_1$ and $p_2$. Let $\gamma_2(p)=p_0$, and let $\gamma_1(p)$ be the solution $x\ge 0$ of $x^2+(1+p_0)x=p_1$. For a report $(x,y)$ let

$$
S(x,y,\omega)=(6x+y) 1_{\omega=1}+(x-2x^2+xy+6y) 1_{\omega=0}-3x^2-2x^3-xy-x^2y-xy^2-3y^2.
$$

Then:

- each of $\gamma_1$ and $\gamma_2$ has a strictly proper score of its own;
- under every $p$ the honest report $(\gamma_1(p),\gamma_2(p))$ earns more on average than any other report in the unit square;
- on no open set of reports is $S$ a sum of a score for $x$ and a score for $y$;
- there are no functions $\phi$, $b$ and no invertible $\psi$ with $E_p[\phi]/E_p[b]=\psi(\gamma_1(p))$ for all $p$.

The same holds for every number of outcomes from three on, if all further outcomes are scored like outcome $2$.

*What it does not say.* The example has two figures and finitely many outcomes. Which figures do allow such joint scores is not answered.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `conjecture14_false` for three outcomes and `conjecture14_false_all_n` for any number from three on, which also says that the score is differentiable. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/frongillo-kash-2015-nonseparable-conj-14/Main.lean`.

*Known before.* The notions, the result for ratios with a common denominator and the conjecture are the work of Frongillo and Kash. Fissler and Ziegel (*Annals of Statistics*, 2016; [arXiv 1503.08123](https://arxiv.org/abs/1503.08123)) write that they reject a conjecture of Frongillo and Kash. That is another one: whether figures can be asked for together of which one cannot be asked for alone. In Conjecture 14 each can be asked for alone.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at later papers of the two authors, at Fissler and Ziegel in the version on arXiv, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the article of Fissler and Ziegel as printed, and the full text of the authors' next paper, [arXiv 1506.07212](https://arxiv.org/abs/1506.07212). OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
