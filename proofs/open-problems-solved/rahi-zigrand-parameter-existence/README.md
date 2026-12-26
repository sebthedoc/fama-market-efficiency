# When a market with costly information has an equilibrium

When does a market in which information costs money have an equilibrium?

*Who asked.* Rohit Rahi and Jean-Pierre Zigrand, Information acquisition, price informativeness, and welfare, *Journal of Economic Theory* 177, 2018, page 572, Section 6, after Proposition 6.7 ([DOI 10.1016/j.jet.2018.07.007](https://doi.org/10.1016/j.jet.2018.07.007)):

"A general characterization of parameters for which an equilibrium exists, beyond the polar cases discussed in Proposition 6.7, is an interesting open question that we leave for future work."

At this point the paper treats symmetric economies in which the values of any two types of traders have the same correlation. That is the scope of our answer.

*The answer.* An equilibrium exists exactly if two explicit inequalities, given below, hold for some number $n$ of types.

*What it means for prices and markets.* If prices tell too much, nobody pays for information, and then prices tell nothing, so that everybody would pay again. This is the old puzzle of Grossman and Stiglitz. In this model there are no noise traders. What keeps prices from telling everything is that different types of traders value the asset differently. The theorem says when this is enough. Information must be cheap, compared with how much the price gives away about a trader's own value through the trades of the others.

*An example with invented figures.* There are two types with the same cost. Let $\alpha$ be the share up to which the price may reveal what a trader could buy, so that buying still pays; the cheaper the information, the nearer $\alpha$ is to one. For two such types the two inequalities say that $\alpha$ must be at least $(1+\rho)/2$, where $\rho$ is the correlation. With $\rho=0.25$ and $\alpha=0.81$ an equilibrium exists: all buy, the price reveals the share $0.625$, and buying still pays. With $\rho=0.5$ and $\alpha=0.25$ there is none. If all buy, the price reveals the share $0.75$, which is too much. If nobody buys, it reveals nothing and all want to buy. Nothing in between works either.

*The exact theorem.* There are $N\ge 2$ types with common correlation $\rho$, where $-1/(N-1)\lt\rho\lt 1$, and positive costs in ascending order. Let $\alpha_i$ in $(0,1)$ be the number that the paper computes from the cost of type $i$ in (14), $a_i=\sqrt{\alpha_i}$ and $S_n=a_1+\ldots+a_n$. An equilibrium with a linear price exists if and only if for some $n$ from $1$ to $N$

$$
\rho S_n\le a_n(1+(n-1)\rho)
$$

and

$$
\rho S_n^2\le (1+(n-1)\rho)(\alpha_1+\ldots+\alpha_n-(1-\rho)).
$$

The same holds for stable equilibria, which is what the paper means by the word. It is also the same as the existence of numbers $\lambda_i$ in $[0,1]$, not all zero, with $\lambda' R\lambda\le(\sum_i a_i\lambda_i)^2$, where $R$ is the matrix of correlations.

*What it does not say.* It is about existence only, not about the number of equilibria. Economies with different correlations are not covered, apart from a remark in the proof on paper.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `RZ.equilibrium_exists_iff`, `RZ.exists_iff_test` and `RZ.exists_iff_without_stability`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/rahi-zigrand-parameter-existence/Main.lean`. Lean starts from the authors' conditions (9), (12) and (13) for an equilibrium. The way from the portfolios of the traders to these conditions is the authors' and is not in Lean.

*Known before.* The model and the conditions are the work of the authors, who also settled two extreme cases. The puzzle goes back to Grossman and Stiglitz (1980).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the thirty-two works that OpenCitations lists as citing the article (by title and abstract), at Zenodo, and at the web by title, authors and topic. We found no earlier solution. The full texts of the citing works were not opened. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
