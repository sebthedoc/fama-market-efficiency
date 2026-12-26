# Hiding the single orders can make every trade size cheaper

Can an auction that hides the single orders be cheaper for uninformed traders at every trade size?

*Who asked.* Marco Pagano and Ailsa Röell, Transparency and Liquidity: A Comparison of Auction and Dealer Markets with Informed Trading, Journal of Finance 51(2), 1996, 579 to 611 ([10.1111/j.1540-6261.1996.tb02695.x](https://doi.org/10.1111/j.1540-6261.1996.tb02695.x)), page 586:

"We conjecture that the batch auction cannot provide lower expected transaction costs to uninformed traders at all trade sizes, but have been able to show this only for some special cases. It remains an open question whether it is always true under the general distributional assumptions used in Theorem 1."

One insider knows what an asset is worth. Some uninformed traders buy or sell for reasons of their own. All orders go to competing market makers, who set the price equal to the expected value given what they see. In the *transparent auction* they see every single order, but not who sent it. In the *batch auction* they see only the sum. An uninformed buyer pays more than the average value, because the order might be the insider's. This extra is the transaction cost. As in the conjecture, the way the insider trades is given and is the same in both auctions.

*The answer.* No, the conjecture is false. There are markets in which the batch auction is cheaper at every trade size. Lean checks an example with one uninformed trader and an example with two. For every number of uninformed traders there is such a market too. That proof is on paper, was read by an AI session that did not write it, and is not in Lean.

*What it means for prices and markets.* It is natural to think that the more the market makers see, the better they can tell harmless orders from informed ones, and the less the harmless ones pay. If this fails for one trade size, one expects another size to gain. The example shows that all sizes can lose from being seen. The market makers break even in both auctions, so what the uninformed save in the batch auction the insider earns less. The differences in our examples are small. And the insider is not allowed to react: one who trades differently in each auction is another question, on which this result is silent.

*An example with invented figures.* An asset is worth $1{,}000$ euros on average. The insider knows the true value. The table gives the five cases with their weights.

| True value, in euros | $900$ | $995$ | $1{,}000$ | $1{,}005$ | $1{,}100$ |
|---|---|---|---|---|---|
| The insider | sells $2$ | sells $1$ | does nothing | buys $1$ | buys $2$ |
| Weight, out of $37$ | $1$ | $10$ | $15$ | $10$ | $1$ |

One uninformed trader sells $2$, sells $1$, does nothing, buys $1$ or buys $2$ with weights $5$, $4$, $3$, $4$ and $5$ out of $21$. Someone who buys one unit pays on average $2.26$ euros above $1{,}000$ in the batch auction and $2.28$ in the transparent one. Someone who buys two pays $8.24$ against $8.27$ euros for each. So the batch auction is cheaper by $0.81$ and by $0.35$ percent of the cost. For sales it is the same.

*The exact theorem.* The assumptions are those of Theorem 1 of the paper (page 585): one insider who knows the value, $m$ uninformed traders with independent orders from one distribution, both distributions symmetric about zero, and an order of the insider that is symmetric and does not decrease with the value. All distributions are finite, which the paper allows (page 600). The insider's order is a function of the value. The cost of an order $u$ is $u$ times the expected price, given that this trader's own order is $u$.

- For $m=1$ and for $m=2$ there is such a market in which the cost in the batch auction is strictly lower than in the transparent auction for every order other than zero that the uninformed traders place. This is in Lean.
- The same is true for every $m\ge1$, with orders of one and two units. This is proved on paper only.

*What it does not say.* We do not say that the insider's way of trading in the example is the best one for the insider. The paper's second open question, on average costs when the insider chooses the strategy (page 597), is not answered. The paper's Theorem 1, which compares the transparent auction with a dealer market, is not touched. The batch auction is not always the cheaper one: in the paper's own example (Table I) it is cheaper for an order of one unit, and the transparent auction is cheaper for an order of two. With two uninformed traders the batch auction in our example is cheaper by only about one part in $80{,}000$ and one in $280{,}000$, and in the examples of the paper proof the gain is smaller still for larger $m$.

*Lean.* The theorem to read is `PaganoRoell.whole` in [Whole.lean](Whole.lean). It covers one and two uninformed traders. The proof for every number is on paper. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/pagano-roell-1996-batch-auction/Whole.lean`. The file defines the market, both auctions and the cost for any number of uninformed traders, and states the conjecture in these words.

*Known before.* The model, the comparison and the conjecture are from Pagano and Röell, who write that they could show it for some special cases. Later papers that we could search compare auctions and dealer markets under other assumptions, for example with normal distributions (Cespa 2001, Bennouri 2003), and do not take up the conjecture.

*How we searched.* On 26 December 2026 we looked at the titles of $312$ of the $316$ works that OpenCitations lists as citing the paper, and searched arXiv, Zenodo and the web. The second search was made by an AI session that had no part in the solution. It also computed the costs again with a program of its own. We found no earlier answer. Some gaps remain. We could not open IGIER working paper 54 of 1993, an earlier version of the article, and the chapter on transparency in the book Market Liquidity by Foucault, Pagano and Röell. OpenAlex was not read, and Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md), for one trader and for every number. An AI session that had no part in the solution held the formal statement against the printed words and followed the paper proof. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
