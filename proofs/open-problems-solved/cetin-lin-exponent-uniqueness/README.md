# The exponent of price impact is unique

When nobody knows how many informed traders there are, do the equations for the price effect of very large orders have only one solution?

*Who asked.* Umut Çetin and Mingwei Lin, A Limit Order Market with Uncertain Informed Trading Participation, [arXiv 2607.04221](https://arxiv.org/abs/2607.04221), version 1 of 5 July 2026, page 20, on their equations (4.1) and (4.2):

"For general distributions of N, although uniqueness is not established theoretically in full generality, it is observed in all numerical specifications considered below. We therefore impose uniqueness in the following comparative statics result."

In their market, suppliers of liquidity post prices for orders of every size. Some orders come from informed traders and the rest is noise. The suppliers do not know how many informed traders there are. They know only the chances of $N=0,1,2$ and so on. The value of the asset lies between a lowest and a highest possible value. The larger a buy order is, the closer its price comes to the highest value. For very large orders the remaining gap follows a power law: it shrinks like $x^\rho$, where $x$ is the size of the order and $\rho$ is a number between $-1$ and $0$. The authors prove that $\rho$ solves equation (4.1). For sell orders the same is true of (4.2).

*The answer.* Neither equation ever has more than one solution between $-1$ and $0$. If two or more informed traders are possible, each has exactly one. So the uniqueness that the authors assumed always holds in that case.

*What it means for prices and markets.* The exponent says how fast large orders use up the distance between the price and the most extreme value. If the equation had several solutions, the shape of the order book far from the current price would not follow from what the suppliers know. It does follow: how likely extreme values are, together with the chances of each number of informed traders, fixes the exponent. The average number of informed traders is not enough, as the authors point out. Their comparison of markets also holds without the extra assumption: when values close to the highest possible one are less likely, the exponent is closer to zero, and large orders move the price less sharply.

*An example with invented figures.* A share is worth between $0$ and $100$ euros, and all values are equally likely. In one market there are $1$ or $3$ informed traders with equal chances. In another there is $1$ with a chance of $90$ percent, and there are $11$ with a chance of $10$ percent. Both have two on average. The only solution is $\rho=-0.711$ in the first market and $\rho=-0.613$ in the second. Suppose that a very large order is priced at $90$ euros, so that the gap is $10$ euros. By the power law an order of twice the size leaves a gap of about $6.11$ euros in the first market and $6.54$ in the second. An order of ten times the size leaves $1.95$ and $2.44$ euros.

*The exact theorem.* Let $\psi$ be a number between $0$ and $1$, which describes how thin the distribution of the value is close to its end, and let $k=\frac{\psi}{1-\psi}$. Let $E$ be the mean under the condition that there is at least one informed trader. Suppose that this has a positive chance and that $N^{1+k}$ has a finite mean. Then the equation

$$
\psi\cdot\frac{E[N^{-(k+1)\rho}]}{E[N^{-k\rho}]}\cdot E[\rho N^{\rho-1}+N^\rho]-1=\rho
$$

has at most one solution $\rho$ between $-1$ and $0$. If $N\ge 2$ has a positive chance, it has exactly one. This is (4.1) with the value of $\psi$ at the upper end, and (4.2) with the value at the lower end. The condition on the mean is the one of the paper.

*What it does not say.* It is about these two equations. That the exponent of the equilibrium solves them is the theorem of the authors. Whether the market has only one equilibrium is another question and is not covered. If there is never more than one informed trader, the equation has no solution between $-1$ and $0$.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `at_most_one` and `exactly_one`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/cetin-lin-exponent-uniqueness/Main.lean`. The equation is typed as it is printed. The market behind it is not in the file. The figures of the example were computed apart from Lean.

*Known before.* The model, the equations, the power law and the comparison of markets are the work of Çetin and Lin. For a known number of informed traders the equation is linear in $\rho$ and has one solution, as they say; the model for that case is in Umut Çetin and Henri Waelbroeck, Power laws in market microstructure (2023). The doctoral thesis of Lin (London School of Economics, 2026) has the same equation and no proof of uniqueness; it says that the equilibrium is verified numerically to be unique.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, which has only one version, at the thesis, at the paper of 2023, at the lists of both authors on arXiv, at the page of Çetin, at OpenCitations, which lists no work that cites the paper, at Crossref for Lin, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not reached: Semantic Scholar and the entry for Çetin in Crossref. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
