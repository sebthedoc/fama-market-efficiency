# One price per unit can lose nearly all that data could earn

Does one price per unit of data always earn at least half of the best?

*Who asked.* Bhaskar Ray Chaudhury, Jugal Garg, Eklavya Sharma and Jiaxin Song, Non-Linear Pricing Restores Tractability for a Data Seller, [arXiv 2609.36589](https://arxiv.org/abs/2609.36589), version 1 of 29 September 2026, page 11:

"Conjecture 1. For a monopolistic data pricing problem, the linearity gap is at most 2, i.e., linear pricing can recover at least half the revenue of the optimal (potentially non-linear) pricing."

Version 1 of an earlier paper of theirs, [arXiv 2602.13897](https://arxiv.org/abs/2602.13897), Section 6.3, page 39, conjectured that the gap is bounded by some constant. Version 2 no longer has that sentence.

*The answer.* The conjecture is false, and no other constant would do in place of 2. One dataset is enough to show it.

*What it means for prices and markets.* Data can be sold to everybody at once, so the seller does not run out. What limits the seller is that buyers have small and large purses. With one price per unit the seller must choose. A high price empties the large purses and shuts out the small ones. A low price keeps the small ones and hardly touches the large ones. A price that rises with the amount avoids the choice: the first part of the data is cheap, the last part dear, and each buyer goes on until their purse is empty. When the purses differ enough, and there are many kinds of them, almost all of what could be earned is lost under a single price per unit. This is about the worst case. In the simulations of the authors the gap was never above $1.1$, and that stands.

*An example with invented figures.* A hundred small firms hold a full set of data to be worth $3$ and can spend $1$ each. Ten middle-sized firms hold it to be worth $30$ and can spend $10$. One large firm holds it to be worth $300$ and can spend $100$. Each may buy any part, and a part is worth its share of the whole. Let the first third cost $1$, the second $10$ and the last $100$. The small firms buy the first third, the middle ones go on into the second, and the large one into the last. Each spends all it has, and the seller earns $300$. With one price per unit the seller does best at $3$ for the whole set. The small firms then spend $1$ each, and the other eleven pay $3$ each, which makes $133$. A price of $30$ brings $130$, and a price of $300$ brings $100$. The ratio is $300/133$, about $2.26$, and thus above 2. More kinds of firms make it larger.

*The exact theorem.* A buyer has a value $\tau\gt 0$ and a budget $b\gt 0$. For an amount $x$ from $0$ to $1$ at the price $p(x)$ the buyer gains $\tau x-p(x)$, takes a best amount with $p(x)\le b$, and among equally good amounts the one that pays the seller most. A price per unit is $p(x)=sx$ with $s\ge 0$.

For every number $C$ there are finitely many buyers and a price schedule $p$, with $p(0)=0$, rising, continuous, convex and straight on pieces of equal length, which earns more than zero and more than $C$ times what any price per unit earns.

In the proof there are $K$ classes of buyers, all with the same total budget. The schedule takes the whole budget of every class. A price per unit takes at most as much as the budgets of two classes. So the ratio is at least $K/2$.

*What it does not say.* The number of buyers grows with $C$. For a fixed number of buyers the theorem says nothing.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `linearity_gap_unbounded`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/data-pricing-linearity-gap/Main.lean`. The figures of the example were computed apart from Lean, in exact fractions.

*Known before.* The model is the work of the authors. They also give a market with $n$ buyers in which the ratio is $2-1/n$. Cheng, Gravin, Munagala and Wang ([arXiv 1809.05207](https://arxiv.org/abs/1809.05207), Section 5) study the sale to a buyer with a budget. Between random menus and fixed prices for several goods, gaps without a bound are known from Briest, Chawla, Kleinberg and Weinberg (2015) and from Hart and Nisan (2019). There the buyers have no budgets, and the goods are not sold by the amount.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of both papers, at new work on the pricing of data on arXiv, and at the web by title, authors and topic. We found no earlier solution. Not opened: the final text of the paper for NeurIPS 2026, and the full texts of Che and Gale (2000) and of Devanur and Weinberg (2017) on buyers with budgets. Semantic Scholar and OpenAlex gave no answers on that day, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
