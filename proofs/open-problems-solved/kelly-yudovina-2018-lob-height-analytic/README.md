# How many orders wait in a book with two active prices

How many orders wait at each price of a limit order book?

*Who asked.* Frank Kelly and Elena Yudovina, A Markov Model of a Limit Order Book: Thresholds, Recurrence, and Trading Strategies, Mathematics of Operations Research 43(1), 2018, 181 to 203 ([10.1287/moor.2017.0857](https://doi.org/10.1287/moor.2017.0857)). We quote the version [arXiv:1504.00579v4](https://arxiv.org/abs/1504.00579). Pages 6 and 7 say:

"Notably, except in the special case to be considered in Section 5.1.3, we have not been able to derive analytic expressions for the equilibrium height of the book (i.e. expected number of bids or asks at a given price in the binned model), or for the joint distribution of the highest bid and lowest ask."

In a *limit order book* buy orders (bids) and sell orders (asks) come at random times, each with a price limit. A new bid is matched at once with the lowest ask if that ask is not above its limit. Otherwise it waits in the book. A new ask is treated in the same way against the highest bid. In the *binned model* there are only finitely many prices. After a long time the book settles into a random balance. The question is how many orders then wait at each price on average.

*The answer.* In part. We take a book with two active prices. Below them there is an endless supply of bids and above them an endless supply of asks, as in one of the authors' own theorems. The order flow is the same on both sides, seen in a mirror. Then the expected number of bids and of asks at each of the two prices is an exact formula in the arrival rates. The joint law of the highest bid and the lowest ask is not found, not even in this book.

*What it means for prices and markets.* The number of waiting orders is the depth of the market: it says how much can be traded before the price moves. In this model nobody reasons about the future, and orders only come and are matched. The formulas show how depth then follows from the flow alone. They also show how it grows without limit when the patient orders nearly outweigh the orders that can be matched with them.

*An example with invented figures.* A share has endless bids at $10.00$ euros and endless asks at $10.03$ euros. The two active prices are $10.01$ and $10.02$. Each minute there come on average one buy order with the limit $10.01$, one with the limit $10.02$ and two that pay any price. Sell orders come in the mirror image: one with the limit $10.02$, one with the limit $10.01$ and two at any price. In the long run $0.70$ bids wait on average at $10.01$ (exactly $\frac{39}{56}$) and $0.19$ at $10.02$ (exactly $\frac{4}{21}$). If two buy orders with the limit $10.01$ come each minute in place of one, one with the limit $10.02$ and three at any price, and sell orders again in the mirror image, then $1.21$ bids wait at $10.01$ and $0.09$ at $10.02$.

*The exact theorem.* Bids arrive at the rate $\lambda_1$ with the lower active price as their limit, at the rate $\lambda_2$ with the higher one, and at the rate $\Lambda$ with a limit above both. Asks arrive in the mirror image. All rates are positive and $\lambda_1\lt\lambda_2+\Lambda$. Write

$$
S_1=\lambda_2+\Lambda,\quad S_2=\lambda_1+\lambda_2+\Lambda,\quad M_1=S_1-\lambda_1,\quad M_2=\lambda_1+\Lambda,\quad\Delta=S_1S_2+\lambda_2M_1 .
$$

Let $B_1$ and $B_2$ be the numbers of bids at the lower and at the higher active price in the long run. Then

$$
E[B_1]=\frac{\lambda_1S_1}{\Lambda M_2\Delta}\left(\lambda_2(\lambda_2+2\Lambda)+\frac{M_2^2S_1+\lambda_1\lambda_2M_1}{M_1}\right),\qquad E[B_2]=\frac{\lambda_2S_2M_1}{M_2\Delta} .
$$

The expected numbers of asks are the same with the two prices exchanged. The part that we add is the formula for $E[B_1]$.

*What it does not say.* This is a small part of the question. The joint law of the highest bid and the lowest ask is not found: we bring it down to one unknown number, the chance that the two active prices are both empty, and we have no formula for this number. For two active prices with unequal flows we have no formula for $E[B_1]$, and for three or more active prices we have none at all. In the model all orders have the same size and are never cancelled.

*Lean.* The theorem to read is `SymStationaryLaw.exact_EB1` in [Main.lean](Main.lean), and `exact_EB2` is the formula for the other price. Lean takes as given a law of the book that is stationary (used for six functions of the book), is the same in the mirror and has finite averages. That there is such a law, and only one, is proved in PROOF.md on paper and not in Lean. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/kelly-yudovina-2018-lob-height-analytic/Main.lean`.

*Known before.* The model is from the article. The special case in its Section 5.1.3 is a book in which all bids are limit orders and all asks are market orders, after Muni Toke. The laws of the highest bid and of the lowest ask, each by itself, can be computed from the article and from Yudovina (2012), [arXiv:1205.7017](https://arxiv.org/abs/1205.7017). The formula for $E[B_2]$ follows from the balance at one price, as in Section 5.1.3, and a book with one active price is a classical chain. We do not count these as ours. Our proof uses the balance of squares and products of the numbers of orders, which is a standard method for queues, together with the mirror symmetry.

*How we searched.* On 26 December 2026 we looked through the titles of the $32$ citing works that Semantic Scholar lists and the $17$ that OpenCitations lists, and opened those nearest to the question. A second search was made by an AI session that had no part in the solution. We found this formula for $E[B_1]$ nowhere. Not read were the version printed in the journal, the thesis of Yudovina, the list of citing works in OpenAlex, and two preprints by Zixuan He on Zenodo (December 2026), of which we saw only the abstracts.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. Another one checked the proof on paper that the stationary law exists. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
