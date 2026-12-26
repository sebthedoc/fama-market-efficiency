# A better source for everybody, without the known condition

When is a source of information better for everyone who learns from what others did?

*Who asked.* Hiroto Sato and Konan Shimizu, Value of Information in Social Learning, [arXiv 2503.05015](https://arxiv.org/abs/2503.05015), version 4 of 30 July 2026, page 14 (also in *Journal of Economic Theory* 237, 2026):

"As a remark, we do not know whether the converse of Theorem 2 holds, or how close this sufficient condition is to being necessary in general."

Theorem 2 gives a sufficient condition for one source to be better than another for everybody: between the two there must lie a source that either tells the whole truth or tells nothing. "Between" is meant in the order of Blackwell, in which a source is better if the other can be made from it by adding noise.

*The answer.* The converse is false. The second half of the sentence, how close the condition comes to being necessary, is not answered.

*What it means for prices and markets.* Investors, lenders and buyers often act one after another. Each has a source of their own and sees what those before did, but not what they knew. A source that is better for one person alone can then be worse for those who come later, because actions pass on less than the signals behind them. So it is of interest when a better source of data makes everybody better off, whatever they have to decide. The authors show that a source does this if it tells the plain truth often enough. Our example shows that it can do so when it tells the plain truth less often than their condition asks.

*An example with invented figures.* A firm is sound or not, with even odds. People guess one after another, and see the guesses before theirs.

- Source A tells the plain truth in $40$ percent of cases. In the others it gives a hint that is right nine times in ten.
- Source B only gives hints, which are right three times in four.

The condition asks source A to tell the plain truth in at least $50$ percent of cases, so it fails. Still, with source A the first three people are right in $94$, $96.4$ and $97.84$ percent of cases, and with source B in $75$, $75$ and at most $84.4$ percent. The theorem says that source A is at least as good for everyone in the line, whatever there is to decide and whatever the odds at the start.

*The exact theorem.* There are two states $H$ and $L$, with any prior chance of $H$ strictly between $0$ and $1$. Source A has the four signals $s_0,s_l,s_h,s_1$, with chances $0,\frac{3}{50},\frac{27}{50},\frac{2}{5}$ in state $H$ and $\frac{2}{5},\frac{27}{50},\frac{3}{50},0$ in state $L$. Source B has two signals, each right with chance $\frac{3}{4}$. Agents $1,2,\ldots$ act in turn, each after seeing the earlier actions and a signal of their own. Then:

- for every finite set of actions, every common payoff $u(a,\omega)$, every agent and every pair of equilibria, the expected payoff with source A is at least that with source B;
- no source that has only the posteriors $0$, the prior and $1$ lies between the two in the order of Blackwell;
- an equilibrium exists for each source and each such problem, so the first statement is not empty.

*What it does not say.* It gives no condition that is both sufficient and necessary.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `SatoShimizuFull.sato_shimizu_converse_false` and `SatoShimizuFull.exists_equilibrium`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/sato-shimizu-social-value-converse/Main.lean`. The figures of the example were computed apart from Lean, in exact fractions.

*Known before.* The order, the sufficient condition, and a case in which the converse does hold (Corollary 2) are the work of the authors. Their Example 2 gives a necessary condition for sources of this kind. With even odds and source B as above, it asks the better source to tell the plain truth in at least about $13.4$ percent of cases.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at arXiv (version 4 is the newest), at the records of citing works, at Zenodo, at older work on the social value of information and on repeated experiments, and at the web by title, authors and topic. We found no earlier solution. Not opened: the print in the journal, Semantic Scholar, OpenAlex and Google Scholar.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
