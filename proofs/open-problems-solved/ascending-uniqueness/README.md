# Two outcomes in an ascending auction with three bidders

Does an ascending auction with three bidders have only one outcome?

*Who asked.* Lawrence M. Ausubel and Jesse A. Schwartz, The Ascending Auction Paradox, working paper, University of Maryland, 5 July 1999, Section 7, pages 15 and 16:

"We conjecture that, in our framework, the uniqueness result does generalize to more than two bidders."

The result for two bidders is that there is only one path of play in a subgame-perfect equilibrium. The paper proves it for two games. In the Unconstrained Eligibility Game a bidder may ask for more again after having asked for less (Theorem 1). In the Monotonic Eligibility Game that is not allowed (Theorem 2).

*The answer.* In the Unconstrained game the conjecture is false. We give three bidders and small price steps for which two equilibria exist, with different first bids, different shares and different gains. For the Monotonic game with small price steps the question stays open.

*What it means for prices and markets.* Many goods that can be divided, such as bonds, power or radio frequencies, are sold while the price rises step by step and buyers say how much they still want. Each buyer has a reason to ask for less early, so that the auction ends at a low price. With two buyers who know each other's values, the theory names one outcome. With three it can leave two, and which one comes about hangs on what the buyers expect of each other late in the auction, in rounds that are never reached. So the values of the buyers alone do not tell what the seller will receive.

*An example with invented figures.* This is the example of the proof. One unit is for sale and can be divided. The price starts at $0$ and rises by $1$ each round, and the bidders take turns. The unit is worth $8.50$, $6.50$ and $3.50$ euros to them. In the first equilibrium bidder 1 asks for about $0.581$ of the unit at price $1$, bidder 2 for about $0.356$ at price $2$, and bidder 3 then ends the auction and takes what is left, about $0.063$, at price $0$. They gain about $4.36$, $1.60$ and $0.22$ euros. In the second equilibrium bidder 1 asks for the whole unit, bidder 2 for $0.4$, bidder 3 leaves, and bidder 1 takes the other $0.6$ at price $1$. They gain $4.50$, $1.80$ and nothing. The seller receives about $1.29$ euros in the first and $1.40$ in the second.

*The exact theorem.* The bidders are $1$, $2$ and $3$, and they move in this order. The price of round $t$ is $t$, and a bid is any share from $0$ to $1$. The auction ends when the standing bids come to at most one unit. The bidder who ends it gets the rest of the unit at the price of their own bid before. The values are $17/2$, $13/2$ and $7/2$. Then for every last round $L\ge 10$ there are two subgame-perfect equilibria, one with the first bid $61/105$ and the gains $(61/14,8/5,2/9)$, the other with the first bid $1$ and the gains $(9/2,9/5,0)$. The price step is small in the sense of Assumption 1 of the paper for each pair of bidders.

*What it does not say.* The paper gives rules for two bidders only; the order of the three and the rule at the end are our extension. The end may come in round 2 or only from round 3 on, and both readings are covered. Both equilibria contain bids above a bidder's value in rounds that are not reached. Theorems 1 and 2 of the paper allow this. In the examples of its Section 6 such bids are excluded, and for that case nothing is claimed here. For the Monotonic game we have only an example with large steps, in which one bidder can never bid below their value.

*Lean.* The file is [Fine.lean](Fine.lean), and the theorems to read are `three_bidders_not_unique_small_increment` and `small_increment`. The example with large steps, for both games, is in [Main.lean](Main.lean). Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/ascending-uniqueness/Fine.lean`. Lean compares each equilibrium with every other plan of a bidder that uses no chance. That plans with chance do no better, and that the result holds without a last round, is on paper.

*Known before.* The auction, the two theorems for two bidders and the conjecture are the work of Ausubel and Schwartz. They themselves point out that bargaining by turns has one outcome with two people and many with three (Osborne and Rubinstein, 1990).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the pages of both authors, at Crossref, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the doctoral thesis of Schwartz, which we did not find, and the list of works that cite the paper. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
