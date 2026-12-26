# Watching the price gives large sellers no other equilibrium

Can large sellers who watch the price settle on another way of selling?

*Who asked.* Xiangge Luo and Alexander Schied, Nash equilibrium for risk-averse investors in a market impact game with transient price impact, [arXiv 1807.03813](https://arxiv.org/abs/1807.03813), version 2, Remark 2.5, page 5 (published in *Market Microstructure and Liquidity* 5):

"Note that the Nash equilibrium for mean-variance optimization is unique, but that we do not know whether the Nash equilibrium for CARA utility maximization is also unique. This has to do with the larger class of adapted strategies that is admitted for CARA utility maximization."

Adapted strategies are plans that may react to all that has happened so far. CARA means that the dislike of risk does not depend on wealth. In December 2026 Deep and Rachev ([arXiv 2612.01403](https://arxiv.org/abs/2612.01403), version 1, page 7) still write that uniqueness is not known.

*The answer.* For traders who shun risk ($\gamma\gt 0$) the equilibrium is the only one: in every equilibrium each trade equals the one of the authors with probability one.

*What it means for prices and markets.* Several large investors must sell given amounts within a few days. Each sale presses the price for a while, so each does better by keeping out of the way of the others. If all may watch the price, one could imagine a second kind of equilibrium, in which everybody sells more after a fall because everybody else does, and falls feed on themselves. The theorem rules this out in the model of the authors. The reason runs backward in time. After the last piece of news nobody has a use for it, since the best way to finish depends only on what is left to sell. So the trades before cannot depend on the news before, and so on back to the start.

*An example with invented figures.* Two traders must each sell one unit, today or tomorrow. A sale of one unit lowers the price by $1$ at once, and half of that is still there tomorrow. Between the days the price moves by chance with a spread of $1$. Without any dislike of risk each would sell two thirds today and one third tomorrow. With $\gamma=2$ each sells six sevenths today and one seventh tomorrow, to carry less risk over the night. The theorem says that with $\gamma=2$ there is no other equilibrium, whatever use they make of the news.

*The exact theorem.* There are $n$ traders with the same risk aversion $\gamma\gt 0$ and trading times $0\le t_0\lt\dots\lt t_N$. Without them the price is $S_0+\sigma B_t$ with a Brownian motion $B$ and $\sigma\gt 0$. A trade at time $s$ presses the price at time $t\gt s$ in proportion to $G(t-s)$, where $G(|x|)$ is strictly positive definite, and there may be a further cost $\theta\ge 0$ for each squared trade. A plan is adapted, bounded and sells the given total. Each trader maximizes the mean of $(1-e^{-\gamma x})/\gamma$, where $x$ is minus the cost. Then the fixed plans in equation (10) of the paper are a Nash equilibrium, and in every Nash equilibrium each trade equals the one in (10) with probability one. The plans may also use private random draws.

*What it does not say.* The authors also allow $\gamma=0$, traders who do not mind risk. For them the same argument works on paper, but it is not in Lean. Traders with different risk aversions, other models of the price, and plans that respond when another trader departs from theirs (which is another game) are not covered.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `luo_schied_unique`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/luo-schied-cara-uniqueness/Main.lean`. That a Brownian motion exists is standard and is not proved in the file. The figures of the example were computed apart from Lean.

*Known before.* The model and the equilibrium are the work of the authors, who also show uniqueness for traders who weigh mean against variance. For two traders who do not mind risk, uniqueness among adapted plans is due to Schied and Zhang (2019).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions on arXiv, at the paper of December 2026, at 13 works that are listed as citing the article, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the text of the journal, and two papers of 2025 on SSRN (5403289 and 5104117) on games of selling among investors who shun risk. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
