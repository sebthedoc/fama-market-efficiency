# Two doubting forecasters can do as well as one

Which forecasts are surest one by one for a given doubt of the whole group?

*Who asked.* Jakob Lønborg Christensen, Christian F. Baumgartner, Morten Rieger Hannemose, Anders Bjorholm Dahl and Vedrana Andersen Dahl, Structural Limits of the Information-Theoretic Uncertainty Decomposition, [arXiv 2609.39591](https://arxiv.org/abs/2609.39591), version 2 of 8 October 2026, Section 3, pages 4 and 5, Conjecture 1:

"Then, for a fixed total uncertainty $TU \lt TU^{\mathcal{D}}_{\max}$, only points in $\mathcal{D}$ can minimize the aleatoric uncertainty AU."

And below it: "We prove it for $C = 2$, where the image of $\mathcal{D}$ does not branch in the (AU, TU) plane (Figure 6). The general case remains open."

There are $N$ forecasts, each with chances for $C$ classes, that is, possible answers. TU is the entropy of the average forecast, and AU the average of the entropies of the single ones. $\mathcal{D}$ holds the groups in which all forecasts are certain except at most one, which hesitates between two classes. $TU^{\mathcal{D}}_{\max}$ is the largest TU in $\mathcal{D}$.

*The answer.* The conjecture as printed is false for every $N\ge 2$ and $C\ge N+2$: two forecasts that hesitate between separate pairs of classes do equally well. This is a tie. It does not change the boundary that the authors draw, and whether that boundary is right for more than two classes stays open.

*What it means for prices and markets.* If a group of forecasters is in doubt as a whole, this can have two reasons: each is in doubt, or each is sure and they disagree. Programs that forecast with many models use the two numbers TU and AU to tell the reasons apart, and the authors ask which pairs of numbers can occur at all. At the edge, single forecasts are as sure as they can be for the doubt of the whole. The conjecture said that the edge belongs to groups with only one doubter. The theorem says that there can be several, as long as no two forecasters give any chance to the same answer. So from a point on the edge one cannot tell how many are in doubt.

*An example with invented figures.* Two forecasters look at four firms, one of which will win a contract. The first gives the first two firms $1/16$ and $15/16$, the second gives the same chances to the other two. For the group TU is $0.927$ and AU $0.234$. Now let the first give $0.178$ and $0.822$ to the first two firms, and let the second be certain of the third. This group is in $\mathcal{D}$, and it has the same two numbers. No group with TU $0.927$ has a smaller AU than $0.234$. The largest TU in $\mathcal{D}$ is at least $1.040$, so the example lies in the range of the conjecture.

*The exact theorem.* Entropies are taken with natural logarithms. For every $N\ge 2$ and $C\ge N+2$ there are a group $P$ outside $\mathcal{D}$ and a group $Q$ in $\mathcal{D}$ with $TU(P)\lt TU(Q)$, such that $P$ has the least AU among all groups with the same TU as $P$.

*What it does not say.* The authors use the conjecture to conclude that the edge of what can occur is the lower edge of the values in $\mathcal{D}$. Our example does not refute this. The conjecture itself stays open for three or more classes when there are at most $N+1$ of them.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `conjecture1_false`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/cbhdd-uncertainty-boundary/Main.lean`. The figures of the example were computed apart from Lean.

*Known before.* The authors show that TU $-$ AU is at most $\log N$ (Theorem 1), which our proof uses, and prove the conjecture for two classes.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at both versions on arXiv, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. The public discussion of the paper on OpenReview was not opened. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
