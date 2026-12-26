# The smallest prediction range and lists of averages

How many figures does it take to know the smallest prediction range?

*Who asked.* Rafael Frongillo and Ian A. Kash, Elicitation Complexity of Statistical Properties, [arXiv 1506.07212](https://arxiv.org/abs/1506.07212), version 3 of 27 August 2020, Section 6, page 18 (*Biometrika*, 2021):

"For example, subsequent to our work, the complexity of the mode is shown to be infinite (Dearborn & Frongillo, 2019), while that of the smallest prediction interval remains open (Frongillo & Kash, 2014)."

The smallest prediction interval is the shortest range that holds at least a given share $\alpha$ of the probability. Its complexity is the least number of figures from which it can be computed, where each figure must be of a kind that can be learned from data by keeping a loss small. The paper has four classes of such figures. The smallest class holds the averages, that is, expected values of some function of the outcome.

*The answer.* For averages the complexity is infinite, for every share $\alpha$ strictly between $0$ and $1$. For the three wider classes the question stays open.

*What it means for prices and markets.* Banks and funds describe risk by a few figures: the mean return, the mean square, the mean of what is lost beyond some fixed level. One would like to read off them the narrowest range that holds, say, $95$ percent of the returns. The theorem says that no fixed finite list of averages allows this for all distributions. Whatever the list, there are two distributions that agree on all its figures while no one range serves for both. Whoever needs that range has to look at the distribution itself, or to assume that it has a special form.

*An example with invented figures.* Take a list of two figures, the mean and the mean square. The return of the first share is $1$, $2$, $6$ or $11$ percent, each with chance $1/4$. That of the second is $-1$, $4$, $8$ or $9$ percent, each with chance $1/4$. Both have the mean $5$ and the mean square $40.5$. The shortest range that holds half of the probability is from $1$ to $2$ for the first and from $8$ to $9$ for the second. Someone who has only the two figures cannot tell which it is. A third figure, the mean cube, would tell these two apart. The theorem says that for every longer list there are again two distributions that it does not tell apart in the way needed.

*The exact theorem.* Let $0\lt\alpha\lt 1$ and let $k$ be any whole number. There are no function $\varphi$ from the real line to $\mathbb{R}^k$ and no rule $f$ that turns $k$ numbers into a closed interval such that, for every probability distribution $p$ on finitely many points,

- the interval $f(E_p\varphi(Y))$ holds at least the share $\alpha$ of $p$;
- it is the shortest such interval whenever there is only one shortest.

It is enough to ask this for distributions on the points $10j$, $10j+1$ and $100(m+1+r)$ with whole numbers $j\lt m$ and $r$. So the same holds for every class of distributions that contains these.

*What it does not say.* It is about averages only. A quantile, such as the median, is not an average of this kind, so a list with quantiles is not covered. The other three classes of the paper (figures learned by strongly convex losses, by strictly convex losses, and all figures with an identification function) stay open. A class that has only distributions with densities needs one more step, which is not written.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `smallest_interval_not_finitely_linear_elicitable`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/frongillo-kash-2015-smallest-interval-complexity/Main.lean`. Lean asks less of the rule $f$, and allows more functions $\varphi$, than the paper does, so its answer covers the definition of the paper.

*Known before.* The notion of complexity, its four classes and the question are the work of the authors. They also show that infinitely many averages are always enough for outcomes on the real line. Frongillo and Kash ([arXiv 1211.3043](https://arxiv.org/abs/1211.3043)) had shown that the smallest interval cannot be learned directly by keeping one loss small. Dearborn and Frongillo ([arXiv 1804.07742](https://arxiv.org/abs/1804.07742)) proved that the complexity is infinite for the mode and for the range of fixed width with the most probability, also in the widest class, and suspected that their methods could serve for the width of the smallest interval.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, read the two works just named, and searched Zenodo and arXiv, also for new work of the last months of 2026. We found no earlier solution. OpenAlex and Semantic Scholar gave no answers on that day, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
