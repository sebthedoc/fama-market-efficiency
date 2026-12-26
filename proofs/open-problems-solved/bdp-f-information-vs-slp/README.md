# Two classes of information costs, neither inside the other

How are two ways to measure the cost of information related?

*Who asked.* Alexander W. Bloedel, Tommaso Denti and Luciano Pomatto, Modeling information acquisition: divergences, duality, and discrete choice, [arXiv 2510.03482](https://arxiv.org/abs/2510.03482), version 2 of 18 August 2026, Section 1, page 7:

"While the classes of f-information and sequential learning-proof costs are known to overlap (both include the family of uniformly posterior-separable costs), a full characterization of their relationship remains an open question."

Economists who study what people choose to know need a price for knowledge. An f-information cost measures how much the signals of a test differ between the possible states of the world, by a fixed formula with a convex function $f$. A cost is sequential learning-proof if nobody can save by learning the same thing in several steps. The uniformly posterior-separable costs measure how much a fixed convex function of the belief rises on average. They lie in both classes.

*The answer.* We give a part. Neither class contains the other. That some f-information costs are not sequential learning-proof follows already from Example 2 in the paper of the authors; we add a natural case, the squared Hellinger cost. In the other direction we give a continuous cost that is sequential learning-proof and not an f-information cost. The classes also share more than the uniformly posterior-separable costs: the total variation cost lies in both. Which costs lie in both, in general, stays open.

*What it means for prices and markets.* What traders know depends on what it costs them to find out, and so do prices. A model has to choose a class of costs. If the cost is not sequential learning-proof, a trader who may learn step by step pays less than the formula says, and the model gives too little information in the price. The result says that this has to be checked for each f-information cost on its own. It also says that a model with f-information leaves out some costs that no splitting can beat.

*An example with invented figures.* An asset is good or bad with equal chances, and full knowledge is priced with the squared Hellinger cost, scaled so that one unit is $1000$ euros. To learn everything at once costs $585.79$ euros. An analyst can instead buy a rough test first, after which the chance of good is $36$ or $64$ percent, and then the full answer. The first step costs $20.10$ euros and the second $531.40$, together $551.50$. So the formula asks for $34.29$ euros more than anybody would need to pay.

*The exact theorem.* There are two states, and $q$ is the belief that the first is true. A test gives a distribution of beliefs with the mean $m$, the belief before the test. Put

$$
H_1(q)=3|q-\frac{1}{4}|,\quad H_2(q)=|q-\frac{1}{2}|,\quad H_3(q)=3|q-\frac{3}{4}|.
$$

Let $L_i$ be the mean of $H_i(q)$ minus $H_i(m)$, and let $C$ be the largest of $L_1$, $L_2$ and $L_3$. Then $C$ is continuous, it never falls when a test tells more, and two steps never cost less than one. But for the belief $\frac{1}{2}$ before the test there is no f-information cost that equals $C$ for all tests with beliefs among $0,\frac{1}{4},\frac{3}{8},\frac{5}{8},\frac{3}{4}$ and $1$. The function $f$ may take the value $\infty$, as in the paper.

*What it does not say.* It does not say which f-information costs are sequential learning-proof. That is the main part of the question and stays open. The examples have two states.

*Lean.* The file is [ContinuousSep.lean](ContinuousSep.lean), and the theorems to read are `max3_not_f_info`, `max3_monotone` and `max3_subadditive`. The squared Hellinger cost (`hellinger_f_info_not_slp`) and the formula for total variation (`mlr_div_eq`) are in [Main.lean](Main.lean). Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/bdp-f-information-vs-slp/ContinuousSep.lean`. The same holds for the second file. Not in Lean: that monotone and subadditive costs are the sequential learning-proof ones (Theorem 1 of Bloedel and Zhong), that the total variation cost is sequential learning-proof and not uniformly posterior-separable (their Theorem 5), and that every convex $f$ of the paper has the properties that the file asks for, which is standard.

*Known before.* The class of f-information costs and the question are the work of Bloedel, Denti and Pomatto. Sequential learning-proof costs are the work of Alexander W. Bloedel and Weijie Zhong, The Cost of Optimally Acquired Information, [arXiv 2511.05466](https://arxiv.org/abs/2511.05466) (2025). They also show that the largest of several such costs is again one (Lemma B.3), so that half of the continuous example is theirs. New here is that it is not an f-information cost.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at both papers in full, at OpenCitations, Crossref and Zenodo, and at the web by title, authors and topic. We found no earlier solution. Five related papers were judged by their summaries only. OpenAlex and Semantic Scholar did not answer, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
