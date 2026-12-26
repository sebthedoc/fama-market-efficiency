# When the budgets of like-minded traders add up

When do two like-minded traders move a price as far as one trader with both budgets?

*Who asked.* Nikhil Devanur, Miroslav Dudík, Zhiyi Huang and David M. Pennock, Budget Constraints in Prediction Markets, UAI 2015. We read [arXiv 1510.02045](https://arxiv.org/abs/1510.02045), version 1 of 7 October 2015, Section 5, page 8 of the file:

"The acute angles property is non-trivial and we have seen that without this property, budget additivity need not hold; we conjecture that it is also a necessary condition."

In a prediction market run by a market maker, traders buy papers whose payoffs depend on the outcome. Each trader has a budget and never risks a larger loss. Budgets are additive if two traders with the same belief, one after the other, always move the prices to a place that one trader with both budgets would choose. The authors prove that this holds when the possible payoffs meet a condition on angles.

*The answer.* The condition is necessary for the quadratic market maker. If a single angle is obtuse, there are a belief, a start and two budgets for which two traders in a row do not end where one trader with both budgets would. With the theorem of the authors this gives an exact rule: for this market maker, budgets are additive if and only if the condition on angles holds. For other market makers the conjecture stays open.

*What it means for prices and markets.* One hopes that a crowd of small traders with good information can do the same as one rich trader. Under a market maker this depends on which papers are for sale. With one paper for each outcome, paying one euro if that outcome comes, budgets add up under the quadratic rule, as the authors show. With papers that pay different amounts in several outcomes they may not. Then the first small trade ties the next trader to losses that one large trade would have avoided, and the price stays further from what the traders know. Who sets up such a market can now test the payoffs beforehand: under the quadratic rule the condition on angles leaves out no market in which budgets are additive.

*An example with invented figures.* Two papers are for sale, and buying one more of a paper raises its price by one euro. There are three outcomes. In the first both papers pay nothing. In the second they pay $8$ and $0$ euros, in the third $20$ and $12$. Drawn as points, these make an angle of $135$ degrees at $(8,0)$. The traders give the outcomes the chances $1/4$, $1/12$ and $2/3$, so to them the papers are worth $14$ and $8$. The prices start at $11.50$ and $3.50$. A trader who can lose $0.25$ euros moves them to $11$ and $4$. A second with $4.50$ euros moves them to $11$ and $5$. One trader with $4.75$ euros would have moved them to about $11.50$ and $4.66$, which is nearer to $14$ and $8$. This trader expects to gain about $4.56$ euros, the two together only $4.25$.

*The exact theorem.* Let $\Omega$ be a finite set of points in $n$ dimensions, the payoffs of the $n$ papers in each outcome, and $M$ the set of all mixtures of these points. The cost function is $C(q)=\frac{1}{2}|q|^2$, so the prices in state $q$ are $q$ itself. A trader who moves the state from $q$ to $q'$ gets, in outcome $\omega$,

$$
U(q',\omega;q)=(q'-q)\cdot\omega-C(q')+C(q)
$$

With budget $B$ the trader may choose only $q'$ with $U(q',\omega;q)\ge -B$ for all $\omega$, and takes a best one for the belief $\mu$. Suppose that budgets are additive on $M$: for every belief $\mu$ and start $q_0$ in $M$ and all budgets $B,B'\ge 0$, if $q$ is best from $q_0$ with $B$ and $q'$ is best from $q$ with $B'$, then $q$ and $q'$ lie in $M$ and $q'$ is best from $q_0$ with $B+B'$.

Then every face $X$ of $\Omega$ that is not empty has acute angles. That is, for each point $\nu$ of $M$ with projection $\bar{\nu}$ on the flat space through $X$, and each $\omega$ in $\Omega$,

$$
(\nu-\bar{\nu})\cdot(\omega-\bar{\nu})\ge 0
$$

A face is the set of outcomes at which some linear function is smallest.

*What it does not say.* It is about the quadratic cost function only. For the logarithmic market maker, which is used more, and for all others nothing is claimed. It does not say how much is lost when an angle is obtuse.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `quadratic_acute_angles_necessary`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/devanur-dudik-huang-pennock-acute-angles-necessary/Main.lean`. The condition in the file is Definition 3.8 of the paper, for the quadratic case. That it agrees with the general Definition 5.1 is Proposition G.1 of the paper, and the other direction, that acute angles are enough, is its Theorem 5.2. Both are taken from there and are not in the file. The figures of the example are not in it either.

*Known before.* The model, the condition, its sufficiency and the conjecture are the work of the authors. They also show one triangle with an obtuse angle in which budgets are not additive (Examples 3.6 and E.2). The limit on losses goes back to Fortnow and Sami (2012). The tools of the proof, separation by a plane and projection on convex sets, are classical (Rockafellar, 1970).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper on arXiv, at its references, at Crossref by authors and by topic, also for later work on quadratic rules with budgets, at OpenCitations and at Zenodo. We found no earlier solution. The conference print could not be opened. OpenAlex, Semantic Scholar and Google Scholar were not used in the second search.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
