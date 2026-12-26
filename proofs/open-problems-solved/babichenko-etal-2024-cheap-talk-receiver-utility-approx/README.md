# Finding the talk that serves the client best

Can one compute, at least nearly, the talk that serves the listener best?

*Who asked.* Yakov Babichenko, Inbal Talgam-Cohen, Haifeng Xu and Konstantin Zabarnyi, Algorithmic Cheap Talk, [arXiv 2311.09011](https://arxiv.org/abs/2311.09011), version 2 of 9 September 2024, Section 5, page 28:

"The hardness of approximating the maximal receiver's utility (or conversely a polynomial approximation algorithm) remains an open problem."

A sender knows the state of the world and says something that costs nothing and binds nobody. A receiver hears it and acts. In an equilibrium neither has a reason to do otherwise. There are often many equilibria, from empty talk to talk that tells much. The authors show that it is NP-hard to find the best one for the sender, even nearly, and the exactly best one for the receiver.

*The answer.* For the receiver a near solution is NP-hard too. NP-hard means that a method which is fast in all cases would give fast methods for a large class of problems for which nobody knows one, and most researchers believe that there is none. With all payoffs between $0$ and $1$, the error can be as small as $1/7620$, added or as a factor.

*What it means for prices and markets.* Advice from brokers, analysts and firms is cheap talk when nobody can check it. Clients and supervisors would like to know how much honest advice a market could give at best, and by which convention of speaking. The theorem says that no fast general method can find such a convention in every market, not even up to a small loss. So one should not expect that talk between advisers and clients settles at the best convention by itself, or that a supervisor can compute it. For small or special markets it may still be done.

*An example with invented figures.* An adviser knows which of three firms has news and whether its share will rise or fall. All six cases are equally likely. The client earns $100$ euros by trading that share in the right direction, and $50$ by a bet that it will move either way. The adviser earns $100$ if the client makes this second bet on the right firm, and $50$ if the client trades it in the right direction. Firm 2 is a rival of firm 1 and of firm 3. If the client trades a rival instead, in the direction of the news, the adviser earns $75$. If the adviser named the direction for two rivals, it would pay to name the wrong one of the two. So the direction can be told only for firms that are not rivals. The best talk tells it for firms 1 and 3 and gives only the name for firm 2. The client then earns $83.33$ euros on average. With many firms one must find the largest group without rivals, and this is a well-known NP-hard problem.

*The exact theorem.* A game has finitely many states with equal chances, finitely many actions, and payoffs from $0$ to $1$. An equilibrium may use any finite set of signals, and both sides may use chance. For each network with $n$ points there is such a game with $2n$ states and $3n$ actions for which the largest expected payoff of the receiver in an equilibrium is

$$
\frac{1}{2}+\frac{\alpha}{2n}
$$

where $\alpha$ is the size of the largest set of points without a link between them. From a formula with $1016M$ clauses of three terms one gets in this way a game with the following property. If at least $(1016-1/20)M$ clauses can be true together, there is an equilibrium with at least $1/2+6773/40640$ for the receiver. If at most $(1015+1/20)M$ can, no equilibrium gives more than $1/2+6767/40640$. The difference is $3/20320$, more than $1/7620$. To tell the two cases apart is NP-hard by a theorem of Berman, Karpinski and Scott (2004), in the form of Lemma A.1 of the paper. So it is NP-hard to compute an equilibrium within $1/7620$ of the best for the receiver, or within the factor $1-1/7620$.

*What it does not say.* It is about finding an equilibrium. For the best value alone the same holds for an estimate that is never too high, or for one with an error below $3/40640$ on either side. The constant is not the best possible. Methods with a larger guaranteed error are not excluded.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `completeness`, `soundness`, `gap_from_max3sat`, `additive_approx_separates` and `multiplicative_approx_separates`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/babichenko-etal-2024-cheap-talk-receiver-utility-approx/Main.lean`. Lean checks the whole step from the formula to the game. Two things are not in Lean: the known theorem that the two cases for the formula are NP-hard to tell apart, which is cited, and the remark that the game can be written down quickly, which is argued on paper.

*Known before.* The question, the result for the sender and the exact result for the receiver are the work of the authors, and so is the form of Lemma A.1. Cheap talk goes back to Crawford and Sobel (1982). The step from formulas to sets of points without links is a standard one.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at its references, at later papers of the authors in Crossref, at OpenCitations and at Zenodo. We found no earlier solution. Not opened: the conference version (EC 2024). OpenAlex, Semantic Scholar and Google Scholar were not used in the second search.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
