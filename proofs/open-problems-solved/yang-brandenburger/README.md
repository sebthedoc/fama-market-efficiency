# Agreement without certainty about one's own opinion

Must two people agree if they need not be certain of their own opinions?

*Who asked.* Erya Yang and Adam Brandenburger, Conditional Probability Spaces and the Structure of Agreement, [arXiv 2605.30017](https://arxiv.org/abs/2605.30017), version 2 of 22 July 2026, Section 5.3, page 11, with two questions:

"First, it is one of the hypotheses of our Agreement Theorem, appearing as a condition for Lemma 3, which establishes saturation. We do not know if our Agreement Theorem remains true or fails without this condition."

"Next, certainty reflection is a hypothesis of Theorem 4 above on when (common) certainty implies (common) knowledge. We do not know if this result holds without certainty reflection."

Aumann showed in 1976 that two people who start from the same beliefs cannot agree to disagree. If each knows the opinion of the other, knows that this is known, and so on, the opinions are equal. Yang and Brandenburger prove this in a model in which each person has a probability for each piece of evidence, also for evidence that had the chance zero before. Certainty reflection says that a person who gives an event the chance $q$ is certain of doing so.

*The answer.* Yes to both. The two theorems hold on finite spaces without certainty reflection, with all other conditions of the paper kept.

*What it means for prices and markets.* The theorem on agreement stands behind the argument that people with the same starting beliefs do not trade on news alone. If the opinions are open to all, they are equal, and there is nothing to bet on. Real people do not always draw conclusions from news that did not come, and so they may misjudge their own opinion. One could hope to explain trade in this way. In this model that is not enough. To have two different opinions that both are certain of, without end, something else must fail: the probabilities of the two do not match, or they do not count an event as possible evidence although they are certain of it.

*An example with invented figures.* A share pays $100$ euros if a drug is approved and nothing if not. Anna hears from a friend if a rival gives up, which has the chance one half and says nothing about the approval. If no call comes, Anna does not draw the conclusion and still gives the call one half. So Anna is not certain of the own opinion about the rival: with a chance of one half it would be one, and not one half. Ben has such a friend at another rival. Both give the approval $70$ percent, whatever they have heard, and value the share at $70$ euros. Could Ben value it at $60$, and both be certain of the two values, certain that the other is certain, and so on? If their probabilities match on what both can learn, the theorem says no.

*The exact theorem.* The space is finite. Each person has a family of events, the possible evidence, that covers the space and is closed under unions and nonempty intersections. For each event $G$ in it there is a probability $p_G$ with $p_G(G)=1$ and $p_G(E)=p_G(F)p_F(E)$ for $E\subseteq F\subseteq G$. In a state the person uses the smallest event of the family that contains it. The family is 1-closed: a part of $G$ with the probability one under $p_G$ is in the family too. An event is common certainty if both are certain of it, both are certain of that, and so on.

- First theorem. Suppose that in the state $\omega$ it is common certainty that one person gives $E$ the chance $q_A$ and the other $q_B$. Suppose also that the two have the same probability on the smallest event that contains $\omega$ and lies in both families. Then $q_A=q_B$.
- Second theorem. If $E$ is common certainty in $\omega$ and $\omega$ lies in $E$, then $E$ is common knowledge in $\omega$: the evidence of both lies inside $E$, both know this, and so on.

*What it does not say.* The other conditions stay. The paper shows by examples that people can disagree if a family is not 1-closed, and that one can be certain of something false without knowing it. The second theorem is for certainty, and says nothing about other chances. Infinite spaces are not treated.

*Lean.* There are two files. The first theorem is `agreement_without_certainty_reflection` in [Main.lean](yang-brandenburger-agreement-no-reflection/Main.lean), and the second is `theorem4_without_certainty_reflection` in [Main.lean](yang-brandenburger-common-certainty-knowledge/Main.lean). Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/yang-brandenburger/yang-brandenburger-agreement-no-reflection/Main.lean`. This holds for both files. Each also has a small example in which all conditions hold and certainty reflection fails. In the paper common knowledge starts from certainty; Lean also proves the second theorem if it starts from knowledge.

*Known before.* The model, both theorems with certainty reflection, the averaging argument at the end of the first and the last induction of the second are the work of Yang and Brandenburger. New is that one can look only at the states with a positive chance in the first theorem, and only at the states where the event is true in the second.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at both versions of the paper, at the authors' lists on arXiv, at older theorems on agreement, at Crossref, at OpenCitations, which lists no work that cites the paper, and at Zenodo. A third AI session searched the web by title and topic. We found no earlier solution. Semantic Scholar did not answer, and OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
