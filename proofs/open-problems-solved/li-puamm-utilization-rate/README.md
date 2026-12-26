# Pooling rare bets helps only by the square root of their number

Can one reserve back claims on rare events at a rate that grows faster than the square root of the number of markets?

*Who asked.* Weilin Li, Stefanos Chaliasos and Jiahua Xu, A Portfolio Underwriting AMM for Tail Liquidity in Rare-Event Prediction Markets, [arXiv 2611.41626](https://arxiv.org/abs/2611.41626), version 1 of 30 November 2026, Section 5.2, page 9:

"Whether $U^\ast$ grows faster than $\sqrt{n}$ remains open, and a faster rate would only favor us and add capacity."

In a prediction market somebody has to sell claims that pay one euro if a rare event happens. If each claim is backed by its full payout, much money is locked for little. The authors propose one seller for $n$ markets with one common reserve. Two rules protect the buyers. The premiums must cover the average payout in the worst share $\sigma_2$ of all cases. Premiums and reserve together must cover it in the rarer worst share $\sigma_1$. The number $U^\ast$ is the largest amount of claims that one euro of reserve can back under these rules, when the claims are spread over the markets in the best way.

*The answer.* No. For independent markets with the same chance $p$, and with $p$ and both levels $\sigma_1$ and $\sigma_2$ fixed, $U^\ast$ is at most a constant times $\sqrt{n}$. The authors show that it is at least a constant times $\sqrt{n}$ (Corollary 2). Together the rate is exactly $\sqrt{n}$.

*What it means for prices and markets.* Bets on rare events are often thin and dear, because selling them ties up money. A common pool helps, since rare events in independent markets seldom come together. The theorem says how far this goes. To back twice as many claims with the same reserve, the pool needs about four times as many independent markets. The authors note that an equal split over the markets is not always the best. A cleverer split can gain a constant factor, but not a better rate. So a seller who wants to grow faster than that has to bring in more money or accept more risk.

*An example with invented figures.* The reserve is $1000$ euros. Each event has a chance of $2$ percent, and the levels are $\sigma_1=0.01$ and $\sigma_2=0.10$, as in the experiments of the paper. With an equal split over $100$ markets the reserve backs claims that pay $55340$ euros in all if every event happens. With $400$ markets it is $129610$ euros, with $1600$ it is $280630$, and with $6400$ it is $592680$. The last step has four times as many markets and gives $2.11$ times as much. The first of these figures is in the paper. The others are our computation, and they are for the equal split, not for the best one.

*The exact theorem.* Let $X_1,\dots,X_n$ be independent, each equal to $1$ with the chance $p$ and to $0$ otherwise. Let $0\lt\sigma_1\lt\sigma_2\lt 1$ and $0\lt p\lt\sigma_2$. Write $T_\sigma(Y)$ for the mean of $Y$ over its worst share $\sigma$, that is, the least value over all $h$ of $h+\frac{1}{\sigma}E\max(Y-h,0)$. Then there is a number $c\gt 0$, which depends only on $p$, $\sigma_1$ and $\sigma_2$, such that for every $n$ and all $u_1,\dots,u_n\ge 0$ with $Y=u_1X_1+\dots+u_nX_n$

$$
T_{\sigma_1}(Y)-T_{\sigma_2}(Y)\ge c\sqrt{u_1^2+\dots+u_n^2}.
$$

By Theorem 2 of the paper, $U^\ast$ is one divided by the least value of the left side over all $u$ with sum one. For these the root is at least $\frac{1}{\sqrt{n}}$, so $U^\ast\le\frac{1}{c}\sqrt{n}$.

*What it does not say.* It covers independent markets with the same chance. Markets that depend on each other, or have different chances, are not covered, nor are chances and levels that change with $n$. The constant is not the best one. The condition $p\lt\sigma_2$ is that of the paper.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `Ustar_le_sqrt` and `f_ge_norm`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/li-puamm-utilization-rate/Main.lean`. The first is the bound on $U^\ast$, the second the inequality above. Two things are taken from the paper and are not in the file: that $U^\ast$ has this form (Theorem 2), and that it is at least a constant times $\sqrt{n}$ (Corollary 2). The figures of the example were computed apart from Lean.

*Known before.* The mechanism, its form as a least value, the lower bound and the question are the work of Li, Chaliasos and Xu. The formula for the mean over the worst share is due to Rockafellar and Uryasev (2000). That the spread of a sum of independent terms grows like the square root of their number is classical.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, which has only one version, at its references, at older theorems on sums of independent terms, at OpenCitations, which lists no work that cites it, and at Zenodo. We found no earlier solution. Semantic Scholar and Crossref did not answer. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
