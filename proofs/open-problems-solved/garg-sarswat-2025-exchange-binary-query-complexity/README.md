# Matching orders takes as many questions as sorting them

How many yes or no questions about prices does an exchange need to match its orders?

*Who asked.* Mohit Garg and Suneel Sarswat, The Exchange Problem, 7th Conference on Advances in Financial Technologies (AFT 2025), LIPIcs 354, article 25, page 25:18, Section 4 (an earlier version is [arXiv 2403.03046](https://arxiv.org/abs/2403.03046)):

"Finally, bridging the gap between the upper and lower bounds on the time complexity of Problem 1 in the binary query model remains open."

Problem 1 is: "Given a set of bids $B$ and a set of asks $A$, find a fair matching over $(B, A)$ of maximum volume." In the binary query model prices are hidden, and one may only ask yes or no questions about two prices at a time. The bounds were of order $n\log n$ from above and $n\sqrt{\log n}$ from below.

*The answer.* For Problem 1 as stated the order $n\log n$ is needed, so the known method is as good as any up to a constant factor. This is about finding the matching. Finding only its volume is not treated.

*What it means for prices and markets.* Some exchanges collect orders for a while and then match as many as they can at once. If prices are kept secret, for example by encryption, the exchange may be able to ask only questions such as "is this bid at least as high as that ask?" How many must it ask? The theorem says that no clever choice of questions does better than sorting all orders by price, up to a constant factor. This holds even if each question may look at all prices at the same time, as long as the answer is only yes or no.

*An example with invented figures.* There are $1{,}000$ bids, at the prices $0,1,\dots,999$, and $1{,}000$ asks at the same prices, but nobody knows which ask has which price. All can trade only if each ask meets the bid with exactly its own price. So the right matching tells the whole order of the asks, and there are $1000!$ of those. Each answer at best halves the number that are left. So at least $8{,}530$ questions are needed in the worst case.

*The exact theorem.* There are $m\ge 2$ bids and $m$ asks for one unit each, so $n=2m$ orders. The bids have the prices $0,\dots,m-1$, and the asks the same prices in an unknown order. A method asks yes or no questions, each of which may depend on all prices of the asks and on the answers so far, and then gives a matching. If the matching is always one of the largest volume, some order of the asks makes the method ask at least

$$
\frac{h\ln h}{\ln 2}
$$

questions, where $h$ is the whole part of $m/2$. The number of questions is also at least the logarithm of $m!$ with base $2$.

*A footnote of the paper.* Footnote 3 on page 25:5 says of a counting argument like the one for sorting that "it fails to deliver any non-trivial lower bound in the binary query model." Our proof is such a counting argument. It uses only that an answer is yes or no and that the matching itself has to be given. We found no reading of the model under which the footnote would exclude it.

*What it does not say.* For finding only the largest volume, counting gives nothing, since there are only $m+1$ possible volumes; there the gap stays open. Methods that draw random numbers are not treated.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `exchange_binary_query_omega_n_log_n` and `unique_max_matching`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/garg-sarswat-2025-exchange-binary-query-complexity/Main.lean`. On paper only: that a matching of volume $m$ among these orders pairs every ask with one bid and is fair, the case of an odd number of orders, and the upper bound, which is due to the authors.

*Known before.* The problem, the method with order $n\log n$ questions and the bound of order $n\sqrt{\log n}$ are the work of the authors. That a method with $d$ yes or no answers can give at most $2^d$ different results is the classical argument for sorting.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the published article, at arXiv, at Zenodo, and at the web by title, authors and topic. We found no earlier solution.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
