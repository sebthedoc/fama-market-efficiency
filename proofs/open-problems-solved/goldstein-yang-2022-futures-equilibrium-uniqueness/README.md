# A futures market with financial traders can have three linear equilibria

Is the linear equilibrium of a commodity futures market with financial traders always unique?

*Who asked.* Itay Goldstein and Liyan Yang, Commodity Financialization and Information Transmission, Journal of Finance 77(5), 2022, pages 2613 to 2667 ([10.1111/jofi.13165](https://doi.org/10.1111/jofi.13165)), page 2627, after Proposition 1:

"Although we cannot demonstrate uniqueness for all parameter values, we have tried various parameter configurations, in particular those that violate the condition $8\tau_\theta(1-\rho^2)\gt\tau_\delta$, and find that the equilibrium is always unique."

The article does not call this an open question or a conjecture. It says that the authors could not show it, and what their trials found.

Producers of a commodity decide how much to make before they know the demand. Each has a rough signal of the part of demand that can be forecast. They also look at the futures price, and there they trade with two kinds of financial traders. Speculators know the part that can be forecast and trade on it. Hedgers trade futures to offset the risk of another investment of theirs. This has nothing to do with the demand for the commodity and is noise to the producers. In a linear equilibrium the futures price is a sum of the news, each with a fixed weight. The article proves that there always is one, and that it is the only one under the condition in the quotation.

*The answer.* It is not always unique. Let $\rho$ be the correlation between the part of demand that nobody can forecast and the return on the hedgers' other investment. If $1-\rho^2$ is at least $\frac{359-35\sqrt{105}}{128}$, about $0.0028$, there is exactly one linear equilibrium whatever the other parameters are. This covers every $\rho$ between $-0.9986$ and $0.9986$. For every $\rho$ closer to $1$ or $-1$ there are economies with at least three.

*What it means for prices and markets.* With several equilibria the same fundamentals can go with different price rules, and a futures price can tell the producers much or little without any change in the facts. The way there is a loop. If the producers learn little from the price, they rely more on their own signals. Then their trades bring more news into the price, compared with the random demand of the noise traders. The hedgers learn from this and run less risk, so they hedge more. If the hedge is almost perfect, they hedge so much that their trades drown the news, and the producers do learn little. The theorem also says that this needs an almost perfect hedge. For all other correlations the article's finding from trials was right, and it is now proved.

*An example with invented figures.* A producer does not know the part of demand that can be forecast; its standard deviation is $10$ euros. In one economy with $\rho=0.99999999$ there are three linear equilibria. A person who sees only the futures price is left with a standard deviation of $0.71$ euros in the first, $2.88$ euros in the second and $7.33$ euros in the third. The economy is the same each time. Other parameters in it are extreme too: for instance, the random demand of the noise traders is very small. So the example shows what the model allows and not what is likely.

*The exact theorem.* An economy is given by the masses and the risk aversions of the speculators and the hedgers, the risk aversion of the producers, the slope of their supply and the precisions of all random terms, all positive, and by $\rho$ with $-1\lt\rho\lt1$. A linear equilibrium is an equilibrium of the article's Definition 1 with a futures price

$$
\tilde{p}=B_0+B_c\tilde{c}+B_\theta\tilde{\theta}+B_\alpha\tilde{\alpha}+B_\xi\tilde{\xi},
$$

where $\tilde{\theta}$ is the part of demand that can be forecast, $\tilde{c}$ the cost, $\tilde{\alpha}$ the known part of the return on the hedgers' other investment and $\tilde{\xi}$ the random demand of the noise traders. Two equilibria are different if these weights differ. For a given $\rho$, every economy with this $\rho$ has exactly one linear equilibrium if and only if

$$
1-\rho^2\ge\frac{359-35\sqrt{105}}{128}.
$$

If this fails, there is an economy with this $\rho$ and at least three linear equilibria.

*What it does not say.* Proposition 1 of the article stands. We do not say that several equilibria occur at usual parameters: the economies we found have $\rho$ very near $1$ or $-1$ and extreme values elsewhere. The line is for all other parameters together. An exact condition in all parameters is not given, and the article's own condition still shows uniqueness for some economies beyond the line. The exact number of equilibria is not shown, nor which one would come about. Prices that are not linear are not treated.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `unique_iff`; `exists_equilibrium`, `three_equilibria` and `equilibrium_iff` are its parts. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/goldstein-yang-2022-futures-equilibrium-uniqueness/Main.lean`. The best choices of all traders, the clearing of both markets and the step to one equation are proved in the file. Three things are written into the definition as in the article: the updating of beliefs for normal variables, the average over the producers and the formula for the spot price.

*Known before.* The model, the equation that describes the linear equilibria, their existence and the first condition for uniqueness are the work of Goldstein and Yang. Several linear equilibria are known from other markets, where traders learn about the supply from their own holdings or where the errors of their signals are correlated: Ganguli and Yang (2009) and Manzano and Vives (2011). New are the economies with three equilibria in this model and the exact line in $\rho$.

*How we searched.* Two searches were made on 26 December 2026. They looked at the printed article, at the titles of the citing works that Semantic Scholar and OpenCitations list ($81$ and $98$), at Crossref, which shows no correction, at later works of the two authors and at Zenodo. We found no earlier solution. The second search also found the first example with three equilibria. The paper of Ganguli and Yang (2009) was not opened. Some gaps remain. The list of citing works at OpenAlex was not read, and Crossref counts more citing works than we have seen. The journal's Internet Appendix could not be opened, since the publisher refused. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
