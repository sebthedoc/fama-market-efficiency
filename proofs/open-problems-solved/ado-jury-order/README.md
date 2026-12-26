# The order in which experts vote

In which order should experts of different ability vote one after another?

*Who asked.* Steve Alpern and Bo Chen, Optimizing Voting Order on Sequential Juries: A Median Voter Theorem and Beyond, [arXiv 2006.14045](https://arxiv.org/abs/2006.14045), version 2 of 9 October 2021, page 24:

"Conjecture 1. For any fixed set of an odd number of distinct abilities for a jury, the ordering that produces the highest reliability is the ADO."

The voters decide between two cases that are equally likely. Each has a private signal, better or worse according to ability, sees the votes before, and votes for the case that now seems more likely. The majority decides, and the reliability is the chance that it is right. In the ADO, the ascending-descending order, the voter of middle ability begins, then come the more able ones upward, and then the less able ones downward. The authors prove that it is best for three voters. On page 25 they write that their search for a counterexample "is far from exhaustive", and that the order is a good rule in practice even if it should not always be the best.

*The answer.* The conjecture is false for five voters. We give five abilities for which another order has a strictly higher reliability.

*What it means for prices and markets.* Credit committees, boards and panels of analysts often speak in turn, and those who speak later follow those before. A price too is formed by traders who come one after another and see what the others did. So the order matters for how much of the knowledge reaches the result. The theorem says that no fixed pattern of ranks is the best in all cases: it depends on how able the members are and not only on who is more able than whom. The rule of the authors stays a good one. In our example it is second among all $120$ orders and loses almost nothing.

*An example with invented figures.* This is the example of the proof. Five members of a credit committee say in turn whether a borrower will pay. Alone, each would be right with a chance of $56.3$, $57.8$, $59.4$, $60.9$ and $62.5$ percent. Number them from 1, the least able, to 5. The ascending-descending order is 3, 4, 5, 2, 1, and its majority is right in $66.7415$ percent of all cases. The order 2, 4, 5, 3, 1 is right in $66.7429$ percent. In a million decisions this is about $14$ more right ones. A bad order costs much more: with 3, 2, 1, 4, 5 the majority is right in only $62.7$ percent.

*The exact theorem.* A voter of ability $a$, from $0$ to $1$, gets a signal $s$ between $-1$ and $1$ with the density $(1+as)/2$ in case A and $(1-as)/2$ in case B. Both cases have chance $1/2$. The voter forms the chance of A from the earlier votes and the signal by Bayes' rule, taking the earlier votes as honest, and votes for the more likely case. For the abilities

$$
\frac{1}{4},\quad\frac{5}{16},\quad\frac{3}{8},\quad\frac{7}{16},\quad\frac{1}{2}
$$

the order $5/16,7/16,1/2,3/8,1/4$ has a strictly higher reliability than the ascending-descending order $3/8,7/16,1/2,5/16,1/4$. So the conjecture is false.

*What it does not say.* The gain here is about $0.000014$ in probability. In a computer search the largest gains we met were about $0.00026$ with five voters and $0.00095$ with seven. This is a search and not a bound. Which order is best for given abilities is not answered. Nothing is said about voters who vote with a plan.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `Jury.conjecture_false` and `Jury.better`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/ado-jury-order/Main.lean`. Lean checks the model with its integrals, the thresholds and the strict inequality. That the order found is the best of all $120$ was computed in exact fractions outside Lean, and the searches are outside it too.

*Known before.* The model, the order, the proof for three voters and the conjecture are the work of Alpern and Chen. They also prove that a best order ends with the last two in falling order, and ours does. They tested the conjecture by simulation on one group of five and on $500$ random groups of seven. For the group of five no order beats theirs by our count either.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at both versions of the paper, at the few works that cite it, at other papers of the authors and on voting in turn, and at Zenodo. We found no earlier solution. Not opened: the journal text (Social Choice and Welfare 58, 2022, pages 527 to 565). OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
