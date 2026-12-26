# Up to memory four, the most generous limit that still works is the best

Which limit on favorable advice is best in repeated cheap talk?

*Who asked.* Haohui Wang, Observable Self-Restraint in Repeated Cheap Talk, [arXiv 2610.33390](https://arxiv.org/abs/2610.33390), version 4 of 6 December 2026, Section 4.4 (page 29) and Section 6 (pages 33 and 34):

"Two questions remain open. The first is the optimal restriction. Under temporal closure, enforceability reduces design to a single number, the cost of a favorable recommendation at the empty record, and the restrictions studied here bring that cost lower than rolling quotas do. Which restriction brings it lowest for a given discount factor and memory is not known."

An adviser learns each period whether the state is good or bad and says "act" (a favorable recommendation) or not. The adviser gains whenever the advice is to act; the listener wants to act only in the good state. The adviser accepts a rule that says after which records of recent advice a favorable recommendation is allowed. With memory $N$ the rule looks at the last $N-1$ periods. It is temporally closed if a record stays allowed when favorable recommendations in it are taken away or moved further back. The cost at the empty record is what the adviser gives up later by using a favorable recommendation now. If it is at least the gain in the bad state, the rule is enforceable: the adviser keeps the recommendation for the good state.

This is not the question of the entry on how close repeated cheap talk comes to its ceiling, which is from the same paper. That one asks how close rules with finite memory can come to the highest payoff.

*The answer.* Wang asks which temporally closed restriction makes a favorable recommendation cheapest for a given discount factor and memory. We answer a part, in the paper's two-state model. Up to memory four these restrictions are nested, and the best one is the largest that is still enforceable. At memory five no single ranking holds for all discount factors: two restrictions change places between $1/2$ and $9/10$.

*What it means for prices and markets.* Analysts and advisers gain from saying "buy" more often than their clients should hear it, and a limit on how often they may say it can make the word credible. The best rule here is the most generous one that still keeps the adviser honest. With a short memory all rules of this kind can be put in one order from strict to generous, so a designer goes down the list and stops at the last one that works. With a memory of five periods there are rules of which neither is more generous than the other, and which of them is cheaper depends on how patient the adviser is. This is a model with two states and not a study of real advisers.

*An example with invented figures.* The good state has probability $1/2$. The adviser gains $1$ euro from a favorable recommendation in the good state and $9$ cents in the bad one. The memory is five, so a rule looks at the last four periods. The first rule allows a favorable recommendation if there was at most one in the last four periods. The second allows it if there was none in the last period. If the discount factor is $1/2$, the cost at the empty record is $1093/11605$ euros, about $9.4$ cents, under the first rule and $20$ cents under the second. If it is $9/10$, the cost is about $31.5$ cents under the first and $9/29$ euros, about $31.0$ cents, under the second. All four costs are above $9$ cents, so both rules keep the adviser honest in both cases. Of these two, the first is cheaper for the impatient adviser and the second for the patient one.

*The exact theorem.* The good state has probability $p$ with $0\lt p\lt1$, the gains are $1$ in the good state and $\ell$ in the bad one with $0\lt\ell\lt1$, and the discount factor is $\beta$ with $0\lt\beta\lt1$. Three things hold.

First, if one temporally closed restriction contains another, its cost at the empty record is at most as high.

Second, for memory $2$, $3$ and $4$ there are $2$, $4$ and $8$ temporally closed restrictions, if two that allow the same records among those that can occur are counted once. They are nested, each inside the next. So the largest enforceable one has the least cost among all enforceable ones, for all $p$, $\beta$ and $\ell$. If none is enforceable, nothing is claimed.

Third, for memory $5$, $p=1/2$ and $0\lt\ell\le1093/11605$, the two rules of the example are both enforceable at $\beta=1/2$ and at $\beta=9/10$. The first has the lower cost at $\beta=1/2$ and the higher cost at $\beta=9/10$. So no single ranking of the temporally closed restrictions fits all discount factors.

*What it does not say.* Which restriction is best at memory five or more stays open. Two rules change places at memory five; we do not say that the best rule changes from one to the other. More than two states are not covered, nor are restrictions that are not temporally closed. The paper shows that such restrictions can do better.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `cost_antimono_of_subset`, `optimal_n2`, `optimal_n3`, `optimal_n4`, `b1_b2_crossing_enforceable` and `no_beta_independent_order_n5`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/wang-2026-optimal-temporally-closed-restriction/Main.lean`. Lean works with the payoff of an adviser who recommends action in the good state only, whenever it is allowed. The paper uses the best payoff the adviser can reach under the restriction. The two agree whenever the restriction is enforceable; this short step is on paper and not in Lean.

*Known before.* The model, the notion of temporal closure and the test at the empty record are the work of Wang. The paper also shows that allowing one more record weakly lowers the cost (page 25), and its Table 1 (page 44) counts $8$ restrictions at memory four and $19$ at memory five. New is that the restrictions up to memory four are nested, with the best one that follows, and that two of them change places at memory five.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, whose newest version is version 4, at its references, at OpenCitations, which lists no work that cites it, and at Zenodo. We found no earlier solution. Semantic Scholar and a general web search were refused, OpenAlex was not asked, and the author's own page and SSRN were not opened. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
