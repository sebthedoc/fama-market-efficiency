# Investing by a joint belief that nobody wants to distort

Can a group invest by its joint belief without giving anybody a reason to misstate theirs?

*Who asked.* Christopher P. Chambers, Federico Echenique and Takashi Hayashi, Manipulation of Belief Aggregation Rules, [arXiv 2405.01655](https://arxiv.org/abs/2405.01655), version 1 of 2 May 2024, Section 5, pages 18 and 19. On page 18:

"A natural question is if we can have any nice strategy-proof rule other than dictatorship or a constant rule."

And on page 19: "Thus, possibility/impossibility remains to be an open question."

Several people invest a common sum. Each has a belief, that is, a chance for each state of the world. A rule turns the reported beliefs into one, and the sum is invested in the way that is best under that belief. A rule is strategy-proof if nobody, by their own true belief, ever gets a better investment by a false report. The authors do not say what a nice rule is.

*The answer.* If all have logarithmic utility, there is a rule for any number of states and any number of people that is strategy-proof and has these properties: it treats all people alike, it follows a group that agrees, and every belief can come out of it. For every other utility function the question stays open.

*What it means for prices and markets.* An investment committee, a family or a fund with several partners must often act on one view although its members hold several. If it takes the mean, a member who disagrees gains by overstating. Then the reports no longer tell what the members think, and the joint view is worth less. With logarithmic utility this can be avoided. The members answer a chain of questions: how likely is the first case; if it does not come, how likely is the second; and so on. For each question the smallest answer counts. Then nobody has a reason to shade an answer. There is a price: the members could sometimes find another investment that all of them like better.

*An example with invented figures.* Two partners invest $800$ euros. There are three cases, and one euro in a case that comes true pays three. The first partner gives the cases the chances $1/2,1/4,1/4$, the second $1/4,1/2,1/4$. If the mean is taken, the first can report $3/4,0,1/4$, and the joint belief is then exactly their own. By our rule the first partner's answers are $1/2$ and $1/2$, the second's $1/4$ and $2/3$. The smallest are $1/4$ and $1/2$, which gives the joint belief $1/4,3/8,3/8$. So $200$ euros go on the first case and $300$ on each of the others. No false report makes this better for either of them. But both would like $240$, $360$ and $200$ euros better, by about as much as $3.6$ percent more money.

*The exact theorem.* Let there be $n\ge 2$ people, at least two states, any prices $\pi_s\gt 0$ and any wealth $w\gt 0$. Under logarithmic utility the best investment for a belief $q$ gives $wq_s/\pi_s$ in state $s$. There is a rule $f$, from the reported beliefs to one belief, such that

- for all beliefs with full support, every person $i$ and every other report, $\sum_s p_i(s)\ln(wf_s/\pi_s)$ is at least as high with the true report $p_i$ as with the other;
- the same holds for beliefs with zeros, in terms of the product $\prod_s f_s^{p_i(s)}$ with $0^0=1$;
- $f(p,\dots,p)=p$, the names of the people do not matter, and every belief is reached;
- no person's belief always comes out, and the result is not always the same, already on beliefs with full support.

*What it does not say.* It is about logarithmic utility only. For $u(x)=2\sqrt{x}$ the same rule fails in our calculations; whether another rule works there is not known. The rule is not efficient, as the example shows. It depends on the order in which the states are numbered, and it can jump where somebody holds a state to be certain. The second open question of the authors, a general condition for strategy-proofness, is not answered.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `ceh_log_positive_resolution`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/chambers-echenique-hayashi-strategyproof-belief-aggregation/Main.lean`. That $wq_s/\pi_s$ is the best investment under logarithmic utility is taken from the paper.

*Known before.* The model and the question are the work of the authors. For two states they point to the median rule. Rules that are only neither a dictatorship nor constant are nothing new either: a vote between two fixed beliefs is one. The worry of the authors comes from a theorem of Zhou (1991): when all convex preferences are allowed, a strategy-proof rule can have no more than a one-dimensional range. Ours has the full range, which is possible because the preferences here are fewer. To choose place by place when preferences are separable is the idea of Border and Jordan (1983), and for one place it goes back to Moulin (1980). The authors note that this way is closed because the beliefs do not form a product. For logarithmic utility they do, if a belief is written as a chain of shares of what is left.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at its references, at Zenodo, and at the web by title, authors and topic, also for the same idea in the theory of exchange. We found no earlier solution. Several older journal papers were not read in full. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
