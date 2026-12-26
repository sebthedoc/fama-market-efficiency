# A market that moves its price a lot needs many trades to settle

Does a prediction market get slower in step with its liquidity number when traders buy one security at a time?

*Who asked.* Miroslav Dudík, Sébastien Lahaie, Ryan Rogers and Jennifer Wortman Vaughan, A Decomposition of Forecast Error in Prediction Markets, [arXiv 1702.07810](https://arxiv.org/abs/1702.07810), version 2 of 21 February 2018 (NeurIPS 2017), Appendix D.7, page 37:

"Thus, for ASD, it is not possible to achieve a linear convergence rate better than $1 - \Theta(b)$. (We conjecture similar behavior for SSD.)"

And on page 39: "While our analysis only applies to ASD, we conjecture that a similar style of analysis can also work for SSD."

In both, a trader drawn at random comes in each round. In ASD the trader buys the best bundle of all securities, in SSD the best amount of one security drawn at random. The number $b$ says how much must be bought to move the price: the smaller $b$, the more each trade moves it.

*The answer.* The conjecture holds whenever every security has an uncertain payoff and there are at least two traders. Without this condition on the payoffs, which is ours, it fails for some markets with two sure securities.

*What it means for prices and markets.* Some prediction markets are run by a program that always offers a price and moves it by a formula after each trade. Whoever runs one has to choose $b$. A small $b$ costs the operator less, and in the end the price is closer to what traders who may trade with each other would agree on. The theorem shows the other side. With a small $b$ each trade moves the price so much that every trader soon stops buying. All traders then buy almost the same amount, so the differences between them, which trade is there to settle, go away only little by little. Halving $b$ about doubles the number of trades needed. This holds also if everybody trades just one security at a time.

*An example with invented figures.* Two traders are equally averse to risk, there are two outcomes, and the price has nearly settled at one half. The program uses the usual logarithmic rule (LMSR). To halve what is left of the error takes about $8$ trades for $b=0.1$, $70$ trades for $b=0.01$ and $694$ trades for $b=0.001$.

*Why sure payoffs are left out.* Take one security that pays $0$ or $1$ with equal chance and is already priced right, and two that surely pay $0$ but are not yet priced so. Nobody differs about the sure ones, so there is nothing to settle between traders, and one trade in each almost does it. With a suitable rule for the prices the mean error shrinks to three quarters in every round, for every $b$.

*The exact theorem.* There are $N\ge 2$ traders with exponential utility, finitely many securities, and a market with cost function $bC(\cdot/b)$, all as in the paper, and the price that clears the market among the traders is one that the program can quote. No sequence of trades ends exactly at the least value of the paper's potential, which the paper assumes too, and no security has a sure payoff. Then there are $\kappa\gt 0$ and $b_0\gt 0$, which depend only on the market and not on $b$ or the start, such that for all $0\lt b\lt b_0$ every number $\gamma$ that bounds the rate of convergence in the sense of the paper's Definition 6.1 has $\gamma\ge 1-\kappa b$. The authors have shown that a rate $1-cb$ with some $c\gt 0$ is reached, so together the rate is $1-\Theta(b)$.

*What it does not say.* The constant $\kappa$ is not claimed to be the best one. A market with exactly one sure security is covered neither by the theorem nor by the example against it.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `SingleSecurity.single_security_rate`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/lmsr-ssd-rate/Main.lean`. Not in Lean: the example with sure payoffs, the authors' own result that $1-cb$ is reached, and that a least value and best trades exist, which the theorem takes as given. The figures of the example were computed apart from Lean, for small errors.

*Known before.* The model, the potential, the rate that is reached and the result for bundles are the work of the authors. To bound such step by step methods from below by the mean of a linear function is known in the theory of optimization.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at later papers of the authors, at seven works that cite it (by title), at Zenodo, and at the web by title, authors and topic. We found no earlier solution. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
