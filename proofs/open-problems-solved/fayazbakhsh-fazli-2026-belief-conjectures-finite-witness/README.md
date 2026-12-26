# Reasons that never come to an end

When people see only some of the others, can every reasonable outcome be justified by finitely many cases?

*Who asked.* Mojtaba FayazBakhsh and MohammadAmin Fazli, Who Observes Whom: Network Rationalizability and Its Complexity, [arXiv 2611.20110](https://arxiv.org/abs/2611.20110), version 1 of 15 November 2026, Section 8, page 12:

"Second, whether belief conjectures always admit finite witness sets, in contrast to Theorem 6.2(ii), is open."

In their model a network says who sees whose behavior. An outcome says how each player acts, with chances. A player may believe anything about the players who are not seen, as long as it fits what is seen and is itself believable. A set of outcomes is self-sustaining if, for each outcome in it and each player, the player's behavior is best against a belief about outcomes in the same set that agree with what the player sees. An outcome is reasonable if it lies in such a set. The set is then a witness for it. A belief may be a single outcome (a point conjecture) or may spread chances over several (a belief conjecture). For point conjectures the authors give a game in which some witnesses must be infinite. In the same game belief conjectures need only finite ones.

*The answer.* No. We give a game of six players with two actions each and a reasonable outcome for which every witness is infinite, also with belief conjectures.

*What it means for prices and markets.* A trader sees the orders of some others and not of the rest, and must decide what to believe about those. The belief should make sense: the unseen traders should also act well, given what they see. To justify one belief one then needs a second case, for this a third, and so on. If finitely many cases were always enough, one could write down the full reasons for an outcome as a finite list. The answer says that this can fail in a small game, even if people may weigh several cases against each other. What is reasonable to believe can thus rest on a chain of cases that never closes.

*An example with invented figures.* Three traders stand in a circle, and each sees the next one. Each buys with a chance of $50$ percent. For trader 1, who sees trader 2, both actions are equally good only if trader 3 buys with half the chance of trader 2. So trader 1 must believe that trader 3 buys with $25$ percent. In that case trader 2 sees trader 3 and must believe that trader 1 buys with $12.5$ percent, and so on: $6.25$ percent, then $3.125$. After ten steps the chance is below $0.05$ percent, and it never repeats. Three watchers, each seen by one trader, make sure that beliefs over several cases do not help.

*The exact theorem.* The players are $1,2,3$ in a circle and three observers $R_1,R_2,R_3$. Player $i$ sees $i+1$ and $R_i$. The observer $R_i$ sees $i+1$ and $i+2$. Action $0$ pays $0$. Action $1$ pays both $i$ and $R_i$

$$
2s_{i+2}-s_{i+1},
$$

where $s_j$ is the action of $j$, $0$ or $1$. Let the outcome be that the three players choose action $1$ with the chance $\frac{1}{2}$ and the observers choose it for sure. This outcome lies in a set that is self-sustaining even under point conjectures. Every set that contains it and is self-sustaining under belief conjectures is infinite. Beliefs may be spread over any finite number of outcomes.

*What it does not say.* We do not say that six is the least number of players, and nothing is shown here about fewer. The first question of the authors in the same section, whether one can always decide if an outcome is reasonable, is not touched.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `belief_conjectures_not_always_finite` and `every_belief_witness_infinite`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/fayazbakhsh-fazli-2026-belief-conjectures-finite-witness/Main.lean`. The network, beliefs and best actions are in the file as the paper defines them. That the formula used for the gain from action $1$ is the difference of the expected payoffs is proved for sure actions (`gain_eq_pure_diff`). For chances it follows because the payoffs are linear, which is not stated in the file.

*Known before.* The model and the question are the work of FayazBakhsh and Fazli. The three players in the circle are their game of Theorem 6.2, with payoffs doubled, and the chain of halvings is their argument for point conjectures. New are the three observers. They make each value that a player may believe in lie on one side of zero, so a mean of zero leaves no choice.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, which has only one version, at its list of references, at OpenCitations, which lists no work that cites it, at arXiv by author, and at Zenodo by title and topic. A general web search on the same day, by topic and by authors and title, found only the paper itself, which lists the question as open. We found no earlier solution. The full texts of the older papers in the list were not opened. Semantic Scholar, OpenAlex and Google Scholar were not searched.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
