# Transparency does not make trading dearer when the insider chooses how to trade

Does transparency still make trading cheaper when the insider can choose how to trade?

*Who asked.* Marco Pagano and Ailsa Röell, Transparency and Liquidity: A Comparison of Auction and Dealer Markets with Informed Trading, Journal of Finance 51(2), 1996, 579 to 611 ([10.1111/j.1540-6261.1996.tb02695.x](https://doi.org/10.1111/j.1540-6261.1996.tb02695.x)). Page 597 says:

"In all the cases that we have examined, the result that transparency enhances market liquidity still holds when the insider's strategy is treated as endogenous. It is still an open question whether this conclusion can be extended to as general a setting as that of Theorem 1, where almost no restrictions are placed on the distribution of insider information and noise trades."

One *insider* knows what an asset is worth. Some *noise traders* buy or sell for reasons of their own. Each sends one order. The market makers do not know who is who, and they set prices so that they expect neither gain nor loss. In a *dealer market* the one who fills an order sees only this order. In a *transparent auction* the market makers see all orders, without names, before they set the price. Theorem 1 of the article says that for every order size the expected cost of a noise trader is lower in the transparent auction, or at least not higher, if the insider trades in the same way in both markets. But an insider who can choose may trade differently in the two. The article shows that a small order can then be cheaper in the dealer market. The question is whether the cost is still not higher in the transparent auction on average over all sizes.

*The answer.* Yes. Take any equilibrium of the transparent auction and any equilibrium of the dealer market in which the insider treats buying and selling alike. The average expected trading cost of a noise trader is not higher in the transparent auction. This holds for all symmetric laws of the value and of the noise orders, for all order sizes and for any number of noise traders. The proof on paper covers all these laws. Lean has checked it for laws with finitely many values and sizes, so the general law rests on the proof on paper.

*What it means for prices and markets.* What the noise traders lose is what the insider gains. When market makers see more of the orders, they can better tell when somebody knows something. One might think that the insider can escape this by choosing other order sizes. The theorem says that this does not help enough to make the noise traders worse off on average. It is a statement about the average over all order sizes. For a single size the auction can be dearer, as the article shows.

*An example with invented figures.* The asset is worth one euro more or one euro less than expected, with equal chance. The insider buys or sells one unit. There is one noise trader, who does nothing with the chance $\frac{1}{2}$ and buys or sells one unit with the chance $\frac{1}{4}$ each. In the dealer market a buy order comes from the insider with the chance $\frac{2}{3}$, so the price is $\frac{2}{3}$ euro above the expected value. In the auction the market makers see both orders. If the other trader does nothing, they know the insider. If there are two buy orders, they know that one of them is from the insider. If there is one buy and one sell order, they learn nothing. Counted over all cases, the noise trader pays on average $33.3$ cents in the dealer market and $25$ cents in the auction.

*The exact theorem.* The value $v$ has a symmetric law with the mean $0$. There are $m\ge1$ noise traders with independent orders from one symmetric law $F$. The insider sees $v$ and sends one order $X$, maybe at random, where $-v$ leads to $-X$ in law. In each market $X$ is best for every $v$ against the expected price, and prices are the expected value of $v$ given what the market makers see, wherever this is defined. The averages of $|vX|$ and of the size of a noise order are finite. Let $C_A$ and $C_D$ be the average expected cost of a noise trader in an equilibrium of the auction and in one of the dealer market. Then

$$
C_A\le C_D
$$

for every such pair of equilibria. The two costs can be equal, as the article shows in one case.

*What it does not say.* We do not show that equilibria exist, and we say nothing about equilibria in which the insider treats buying and selling differently. The article assumes this symmetry in its Theorem 1. That the averages are finite is our addition, because the average costs need it. The comparison is between the transparent auction and the dealer market, as in Theorem 1. The article also has a batch auction and a continuous auction, and these are not treated here.

*Lean.* The theorem to read is `PR.main` in [Main.lean](Main.lean). It is for finitely many values and order sizes and for every number of noise traders. Laws with infinitely many values or sizes, such as the normal law, are only in the proof on paper. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/pagano-roell-1996-endogenous-average-cost/Main.lean`. The theorem `PR.Example.nonempty` shows that the assumptions can be met.

*Known before.* The model and Theorem 1 are from the article, and one step of our proof is close to the proof there. The article also proves the result for an insider who can commit to a strategy in advance (Proposition 1), for one order size (Proposition 2) and for two sizes with two values (Proposition 4). That the gain of the insider is the cost of the noise traders is used there too.

*How we searched.* On 26 December 2026 we read the titles of the $367$ works that OpenCitations lists as citing the article and opened those nearest to the question. A second search was made by an AI session that had no part in the solution. We found no earlier proof. Some texts could not be opened: two earlier versions of the article (IGIER Working Paper 54 and LSE Financial Markets Group paper 150) and the section on the transparency of orders in the book Market Liquidity by Foucault, Pagano and Röell. Boulatov and George (2007) find the opposite in another model, in which the dealers themselves have information.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
