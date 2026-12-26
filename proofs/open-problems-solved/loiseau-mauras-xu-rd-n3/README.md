# The best honest rule for three bidders is NP-hard to compute

How long does it take to find the best honest rule for three bidders?

*Who asked.* Patrick Loiseau, Simon Mauras and Minrui Xu, Complexity of Auctions with Interdependence, [arXiv 2603.18668](https://arxiv.org/abs/2603.18668), version 1 of 19 March 2026, Section 5.2, page 27 (also EC 2026):

"Importantly, we will need to have $n = 4$ agents, as embedding an arbitrary formula within an instance with only three agents is not feasible with our current construction. We leave the complexity of computing $R^\ast_D$ when $n = 3$ as an intriguing open question."

*The answer.* In the general model of the paper, where a value need not rise with the information, it is NP-hard. This holds also for telling apart the cases in which the best ratio is $1$ and in which it is above $\beta$, for every number $\beta\gt 1$. If all values must rise with the information, the question stays open.

*What it means for prices and markets.* Bidders for an oil field or a company each hold a piece of information, and what the thing is worth to one depends on what the others know. A seller who wants it to go to the bidder who values it most must ask for that information, in a way that makes the truth the best reply. Not every rule can do this, so some value may be lost. The ratio $R^\ast_D$ measures the loss for the best rule without chance: at $1$ nothing is lost, at $4$ the winner may hold only a quarter of the highest value. The theorem says that already with three bidders there is no quick general method to find this number, or even to tell no loss from a large one, unless P = NP.

*An example with invented figures.* The proof turns logic puzzles into auctions. A puzzle has some yes-or-no variables and some conditions, each of the kind "at least one of these three statements is true". Take $10$ variables and $20$ conditions. The auction then has three bidders, each with $91$ possible pieces of information, and a table with three values for each of the $753,571$ combinations. If the puzzle has a solution, some honest rule always gives the good to a bidder who values it most. If it has none, every honest rule will for some information pick a bidder with only a quarter of the highest value. So whoever could find the best rule quickly could also solve the puzzles quickly.

*The exact theorem.* There are three agents with signals from $1$ to $k$ and whole positive values $v_i(s)$. A rule gives the good to one agent for each $s$. It is truthful if an agent who gets the good still gets it when only their own signal changes and their own value rises by this. Its ratio is the largest value of $\max_j v_j(s)$ divided by the value of the agent chosen at $s$. For every formula in which each clause has three literals, with $n$ variables and $m$ clauses, and for every whole number $c\ge 4$, there is an explicit table with $k=n+4m+1$, such that the least ratio of a truthful rule is $1$ if the formula can be satisfied and $c$ if it cannot.

*From this to NP-hard.* The table has $3k^3$ entries of about $\log(c(n+m))$ digits. Each entry is found by going through $n+13m$ marked cells, whose places are given by formulas. So the table can be written down in polynomial time. This step is on paper.

*What it does not say.* The paper builds its example with four agents so that values rise with the signals. Ours with three does not have this property.

*Lean.* The file is [General.lean](General.lean), and the theorem to read is `main_gap_theorem`; `mkInstance_le` bounds the entries of the table. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/loiseau-mauras-xu-rd-n3/General.lean`.

*Known before.* The model, the theorem for four agents, the result for two and the question are the work of Loiseau, Mauras and Xu. That satisfying such formulas is NP-hard is classical.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at Zenodo, and at the web by title, authors and topic, also for older theorems on matchings in three dimensions. We found no earlier solution. Not opened: the text in the proceedings, and the lists of citing works in Semantic Scholar and OpenAlex. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
