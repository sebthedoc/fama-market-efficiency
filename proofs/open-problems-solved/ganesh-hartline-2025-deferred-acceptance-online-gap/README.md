# One thing, many takers, and a price that is lost

How much is lost when a thing goes to whoever will wait for it, and the waiting is of no use to anybody?

*Who asked.* Aadityan Ganesh and Jason Hartline, Combinatorial Pen Testing (Or Consumer Surplus of Deferred-Acceptance Auctions), at the conference ITCS 2025, [LIPIcs volume 325, article 52](https://doi.org/10.4230/LIPIcs.ITCS.2025.52), Section 7, page 52:20:

"We conjecture that the approximation guarantees obtained by applying the reduction framework are not tight, and can be strengthened to $(1+o(1))\ln n$ in both these environments, like in the IID setting (Section 5)."

The authors speak of pens. One wants the pen with the most ink, but the only way to learn how much ink there is, is to write, and that uses it up. As they show, this is the same as giving a thing to one of $n$ people when the price that a person pays is lost to all. The guarantee compares what is left on average, value minus price, with the mean of the highest value, which only somebody who knew all values could reach. The two environments are those in which people come one by one, either in an order that the rule chooses (sequential) or in an order that is given (oblivious).

*The answer.* For one thing to give away the conjecture is right if the rule chooses the order, or knows the order when it sets its prices. The case in which the prices must be fixed without knowing the order stays open, and so does the case of several things under the constraints of a matroid.

*What it means for prices and markets.* Some prices are paid in ways that help nobody: hours in a queue, forms to fill in, computing power that is burnt. Such a price still sorts people by how much they want the thing, but the sorting eats up part of what it finds. The theorem says how much must be given up if the prices are chosen well: with $n$ people, not more than a factor of about the logarithm of $n$, and this also when they come one by one and must be answered on the spot. No rule can promise a better factor for all cases, as was known.

*An example with invented figures.* A flat is given to one of ten people who come in turn. To each of them it is worth $10$, $40$ or $100$ hours of waiting, with chances $0.7$, $0.2$ and $0.1$, and the rule does not know which. If the flat goes to the first person without a wait, $25$ hours of value are gained on average. The best prices ask for a wait of $40$ hours from each of the first four, $10$ from each of the next five, and nothing from the last, where only those take it to whom it is worth more than the price. That leaves about $50.7$ hours on average. The mean of the highest value is about $78.2$, which is $1.54$ times as much. The theorem promises that this factor is never above $6.50$ for ten people, whatever the chances are.

*The exact theorem.* Let $v_1,\dots,v_n$ be independent and not negative, each with finitely many possible values, and let $n\ge 1$. The people come in the order $1,\dots,n$. The first one whose value is above the price $p_i$ takes the thing and pays. Then there are prices $p_i\ge 0$, which may depend on the distributions and on the order, such that

$$
E[\max_i v_i]\le \left(\sqrt{\ln(n+1)}+1\right)^2\cdot E[v_j-p_j],
$$

where $j$ is the person who takes the thing, and the difference counts as $0$ if nobody does. The factor divided by $\ln n$ tends to $1$. Since this holds for every order, it holds for one that the rule chooses.

*What it does not say.* The factor comes near to $\ln n$ slowly: it is $6.49$ for ten people, where $\ln n$ is $2.30$, and $22.3$ for a million, where $\ln n$ is $13.8$. Prices that do not depend on the order are not covered, and the paper does not say plainly whether the rule may know the order in the oblivious case. Corollaries 28 and 30 of the paper, on matroids, are not improved.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `single_item_online_ln_n_bound`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/ganesh-hartline-2025-deferred-acceptance-online-gap/Main.lean`. Two steps are on paper only: distributions with infinitely many values and a finite mean, and the rule of the paper that a person whose value is equal to the price takes the thing. In the second case the factor holds up to any small amount.

*Known before.* The problem of the pens is due to Qiao and Valiant, and so is the lower bound which shows that a loss of about $\ln n$ cannot be avoided. The link to auctions, the bounds with a further factor of $2$ or $e/(e-1)$, and the conjecture are the work of the authors. Upper bounds of this order go back to Hartline and Roughgarden (2008), who studied payments that are lost when all bids are known at once.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the one later work that OpenCitations lists as citing the paper (Ezra, Schoepflin and Shaulker, 2025, read by its summary), at Zenodo, and at the web by title, authors and topic. We found no earlier solution. The full version of the paper ([arXiv 2301.12462](https://arxiv.org/abs/2301.12462)) was not compared with the one in print. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
