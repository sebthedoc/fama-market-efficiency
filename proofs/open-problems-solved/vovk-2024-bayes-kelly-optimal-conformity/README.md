# Betting against random order

Is there one best way to bet against the claim that data come in random order?

*Who asked.* Vladimir Vovk, An optimality property of the Bayes-Kelly algorithm, [arXiv 2402.03035](https://arxiv.org/abs/2402.03035), version 1 of 5 February 2024, Section 4, page 9:

"The most obvious open problem arising in connection with Theorem 3.2 is whether there is a way of extending the Bayes-Kelly algorithm and (8) to the case when the conformity measure A also needs to be chosen optimally. When only given the alternative hypothesis Q, how do we choose the pair (A, B), where B is the betting martingale, optimally?"

Somebody claims that the observations were drawn independently from one and the same distribution, so that every order of them is equally likely. A sceptic tests this by betting. The conformity measure $A$ says how to rank each new observation among those seen so far. If the claim is true, every rank is equally likely, and no bet on the ranks can gain on average. The sceptic has a theory $Q$ of their own and wants the capital to grow as fast as possible if $Q$ is true, measured by the mean of its logarithm. Theorem 3.2 of the paper, with formula (8), says that for a fixed $A$ one way of betting is best at each step.

*The answer.* If $A$ may be chosen too, this does not carry over. We give a theory $Q$ for three observations such that no pair $(A,B)$ is best after the second and also after the third. So the theorem cannot be extended with the words "at each step". How to find the best pair for a given number of steps, other than by trying all rankings, stays open.

*What it means for prices and markets.* Many tests of a trading record ask if the days could just as well have come in another order. If they could, there is no trend to use and no change to fear. Such a test can be run as a bet that goes on day after day. Then one has to decide what counts as a strange day. The theorem says that the right choice depends on how long one means to go on. The ranking that finds the most in a short record can give away part of what a longer one would show, and the best for the longer one can look useless at first. So the length of the test should be fixed before the ranking is chosen.

*An example with invented figures.* This is the example of the proof. On each of three days a price falls ($0$), stays ($1$) or rises ($2$). The sceptic believes that the days are stay, fall, rise with chance $1/2$, fall, stay, fall with chance $1/4$, and rise, fall, stay with chance $1/4$. A ranking that is best after two days ranks a fall on the same side of both other results. It makes the capital grow by a factor of $1.140$, taken as the exponential of the mean logarithm. With such a ranking the factor after three days is at most $1.784$. The best that any ranking can reach after three days is $2.265$. But it gives no gain at all in the first two.

*The exact theorem.* Let $Q$ be the distribution on three observations with the values $0$, $1$ and $2$ which gives $(1,0,2)$ the chance $1/2$ and $(0,1,0)$ and $(2,0,1)$ the chance $1/4$ each. There are no conformity measure $A$ and bets on the ranks such that the mean of $\ln S_2$ under $Q$ is the largest that any pair can reach and the mean of $\ln S_3$ is so as well, where $S_N$ is the capital after $N$ observations. Every ranking that is best at step $2$ falls short at step $3$ by at least $(1/8)\ln(27/4)$, about $0.239$. Ties in the ranking are allowed and are broken at random, as in the paper.

*What it does not say.* It is one theory $Q$. For other theories one pair can be best at every step. For finitely many possible values and a fixed number of steps a best pair always exists, since only finitely many rankings matter. That follows from formula (8) and does not tell how to find it quickly. Infinitely many values, and records without an end, are not treated.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `no_pair_optimal_at_both_2_and_3`. The gap is in `greedy_conformity_strictly_suboptimal`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/vovk-2024-bayes-kelly-optimal-conformity/Main.lean`. Lean speaks of the order of the ranks on the four sets of values that can occur under $Q$, and of bets that are constant on each rank. That this covers every conformity measure and every bet is on paper.

*Known before.* The way of betting, its best property for a fixed ranking and the question are the work of Vovk. He rests on a lemma from his book with Shafer (2019). To bet so that the mean logarithm grows fastest goes back to Kelly.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at the working papers on the author's page, at Zenodo, and at the web by title, author and topic. We found no earlier solution. Not opened: the full text of the author's later works on testing with e-values. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
