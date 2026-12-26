# The trading cost that keeps linked markets calm

How large must trading costs be so that several traders in several assets do not trade back and forth?

*Who asked.* Francesco Cordoni and Fabrizio Lillo, Instabilities in Multi-Asset and Multi-Agent Market Impact Games, [arXiv 2004.03546](https://arxiv.org/abs/2004.03546), version 4, Section 5.3.2, page 30. After the conjecture of Luo and Schied (2020) for one asset they write:

"therefore, given the results of Section 5, our conjecture is that"

and then comes their equation (14):

$$
\sup_{N,\gamma}\theta^\ast(M,J,N,\gamma)=G(0)\frac{(J-1)\lambda_{\max}}{4}
$$

Here $J$ traders trade $M$ assets at $N+1$ dates. Each order moves the prices, also those of linked assets, and the effect fades with time. The number $\gamma$ is their aversion to risk. An order of size $x$ also costs $\theta x^2$. If $\theta$ is small, the best plans may swing between buying and selling even for somebody who only wants to sell. Then the market is called unstable. The number $\theta^\ast$ is the border below which this happens.

*Answered earlier.* Zhouding Liu, Transaction-Cost Thresholds, Optimal Fees, and Risk Heterogeneity in Transient-Impact Games, 5 November 2026 ([10.5281/zenodo.23974653](https://doi.org/10.5281/zenodo.23974653)), states the formula as Corollary 9.1, equation (68), on page 23, and says that it agrees with equation (14) of Cordoni and Lillo. Our answer came later, on 26 December 2026, and our search had missed this paper. We have read that section but have not checked the proof.

Liu's result is the more general one. It holds for every effect that fades along a convex curve and meets a condition of positivity, for every horizon, for all finite sets of dates and for every common aversion to risk, when the two matrices commute. Ours is for the exponential effect and equal steps only. Liu's Theorem 5.1 also gives exact borders for a given number of dates for one asset, where this page has two bounds. What this page adds is a proof checked by Lean.

*The answer.* The formula is right, in the setting in which it was stated and somewhat beyond it.

*What it means for prices and markets.* When several funds sell the same assets, each wants to be ahead of the others and may then buy back at the low price. Orders go back and forth, and prices swing without any news. A cost on trading, such as a tax or a fee that grows with the order, stops this. The theorem says how large it must be. It grows with the number of traders and with the strength of the link between the assets. One number describes the link: the impact of trading the most strongly linked mix of the assets. So a cost that is enough for each asset by itself can be too small when the assets are linked.

*An example with invented figures.* Four funds sell three assets. The price effect of an order is $1$ in its own asset and half as much in each of the other two. The largest eigenvalue is then $2$, and the formula gives the border $1.5$. For a single asset it would be $0.75$. Let there be eleven dates and no aversion to risk, and let all four funds sell the same amount of each asset. With $\theta=0.2$ the plan of each fund is to sell $73$ percent of its holding at once, then to buy back $40$ percent, to sell $34$, to buy back $14$, and so on. With $\theta=1.5$ it sells $46$ percent at once and then between $5$ and $6$ percent at each date, and never buys. For these eleven dates the border itself is $1.18$. With $301$ dates it is $1.49$.

*The exact theorem.* The dates are $k/N$ for $k=0,\dots,N$, and the effect of an order fades as $G(t)=e^{-t}$. The cross-impact matrix $Q$ is symmetric with positive eigenvalues, the largest being $\lambda_{\max}$, and the covariance matrix of the prices commutes with $Q$. A cost $\theta$ is stable if the fundamental solutions of the paper have no negative entry in any of the virtual assets, that is, the mixes of assets that belong to the eigenvectors of $Q$. Then for all $M\ge 1$, $J\ge 2$, $N\ge 1$ and $\gamma\ge 0$

$$
\frac{\lambda_{\max}}{2}\left(Je^{-1/N}-\frac{J+1}{2}\right)\le\theta^\ast(M,J,N,\gamma)\le\frac{(J-1)\lambda_{\max}}{4}
$$

and so the supremum over $N$ and $\gamma$ is $(J-1)\lambda_{\max}/4$. For the matrix of the paper, with ones on the diagonal and $q$ between $0$ and $1$ elsewhere, $\lambda_{\max}=1+q(M-1)$. The paper takes $q=1/2$.

*What it does not say.* It is about effects that fade exponentially and about equal steps in time. It does not give the border for a given number of dates, only the two bounds. Covariances that do not commute with $Q$ are not covered.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `cordoni_conjecture_eq`, `cordoni_one_factor_eq` and `thetaStar_bounds`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/cordoni-multi-asset-threshold/Main.lean`. The game itself is not in the file. That the best plans are made up of the fundamental solutions, asset by asset, is Theorem 3.6 and Section 5.3.1 of the paper, and the paper computes $\theta^\ast$ from these solutions too.

*Known before.* The formula itself is in the paper by Liu named above, which also proves the case of one asset. The formula also follows from two other printed results taken together. Deep and Rachev ([arXiv 2612.01403](https://arxiv.org/abs/2612.01403), Corollary 2.4, 1 December 2026) prove the case of one asset, for every effect that fades along a convex curve. Section 5.3.1 of Cordoni and Lillo reduces several assets to one at a time. Our proof uses neither for the bounds. For two traders without aversion to risk Cordoni and Lillo prove the formula themselves (Theorem 5.4). The conjectures for one asset are those of Schied and Zhang (2019) and of Luo and Schied (2020).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at the full text of Deep and Rachev, at Zenodo, and at the web by title, authors and topic. They missed the paper by Liu. A search in the records of DataCite later on the same day found it. Not opened: the thesis of Cordoni, where the conjecture stands too, and the journal text (Annals of Operations Research 336, 2024). OpenAlex, Semantic Scholar and Google Scholar were not used in the second search.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
