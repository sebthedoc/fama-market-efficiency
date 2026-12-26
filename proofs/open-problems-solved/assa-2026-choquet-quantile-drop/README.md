# A small step in the level can halve the number of models

How far can the number of models behind a cautious risk rule fall when the level rises a little?

*Who asked.* Hirbod Assa, Choquet quantiles: minimal axioms, worst-case representations and risk sharing, [arXiv 2612.33680](https://arxiv.org/abs/2612.33680), version 1 of 20 December 2026, Section 7, page 18, as the first of three open questions:

"Can $k(v,\cdot)$ drop by more than $2$? The decrease is $1$ or $2$ in all examples we know (Proposition 4.11)"

"we do not know whether more late bundles can do so in a way that lowers $k$ by more than $2$."

Value-at-Risk at the level $\alpha$ is the largest amount that the loss reaches with a chance above $\alpha$. It needs one probability model. Who does not trust a single model can take several and use the largest result. A Choquet quantile starts from the other side. It says for each event whether it counts or not, and the risk of a loss is the largest amount $x$ for which the event "the loss is at least $x$" counts. Assa asks how many models are needed to write such a rule $v$ as a worst case of Value-at-Risk at the level $\alpha$. The least number is $k(v,\alpha)$.

*The answer.* Yes. On $8$ states there is an example that needs $8$ models at $\alpha=5/8$ and at most $4$ at every level just above it. With more states the drop can be made as large as one likes: at least $2r$ on $2r+4$ states, for every $r$. This answers the first of the three open questions in Section 7 of the paper; the other two, on infinite spaces, remain open.

*What it means for prices and markets.* Banks and supervisors often state caution as a list of models or stress scenarios, and a longer list looks like more caution. The result says that the length of the list can depend on a small detail. The rule is the same and gives the same capital for each position, but a level of $62.5$ percent needs eight models and a level of $65$ percent at most four. So the number of models should not be read as a measure of how unsure somebody is.

*An example with invented figures.* There are eight states of the market: $0$, $1$, $2$, $z$ and $x_1,x_2,x_3,x_4$. An event counts if it contains one of nine groups of three states: $0,1,2$, or $0,1,x_i$, or $2,x_i,z$. A position that loses $100$ euros in the states $0$, $1$ and $x_1$ has the risk $100$ euros. One that loses $100$ euros in $0$, $1$ and $z$ has the risk zero. At the level of $62.5$ percent one model can serve the group $0,1,x_1$ with the chances $25$, $25$, $18.75$, $18.75$ and $12.5$ percent for $0$, $1$, $2$, $x_1$, $z$. It gives the group $68.75$ percent, and no event that does not count more than $62.5$. But no model can do this for two of the eight groups with an $x_i$, so there must be eight. At the level of $65$ percent the chances $27.5$, $27.5$, $12.5$, $12.5$, $12.5$ and $7.5$ percent for $0$, $1$, $2$, $x_1$, $x_2$, $z$ serve two groups at once, with $67.5$ percent each. Four such models are enough.

*The exact theorem.* The states are $0,1,2,z$ and $x_1,\dots,x_{2r}$, with $r\ge1$. An event counts, $v(S)=1$, if it contains one of the sets

$$
A_0=(0,1,2),\qquad A_i=(0,1,x_i),\qquad B_i=(2,x_i,z),\qquad i=1,\dots,2r.
$$

A set of probabilities represents $v$ at the level $\alpha$ if each event that does not count has at most the chance $\alpha$ under all of them, and each event that counts has a chance above $\alpha$ under at least one. Then $k(v,\frac{5}{8})=4r$, and $k(v,\alpha)\le2r$ for all $\alpha$ with $\frac{5}{8}\lt\alpha\lt\frac{11}{16}$.

*What it does not say.* Just above $\frac{5}{8}$ we give an upper bound and not the exact number, so the drop is at least $2r$. For a larger drop the example has more states; for one fixed rule the number does not fall without limit. We do not say that eight states are the fewest for a drop of more than $2$.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `drop_ge_four_on_8_states` and `unbounded_drop`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/assa-2026-choquet-quantile-drop/Main.lean`. Lean works with the two conditions on events in the theorem. That they say the same as equality of the two rules for all losses is Lemma 2.2 of the paper, which is cited and not proved in Lean.

*Known before.* The model, the question, the example with $r=1$, in which the number falls from $4$ to $2$ (Proposition 4.11(c)), and the idea of groups that become usable together only above a level are the work of Assa. New is that more such groups can be added without disturbing each other.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, which has only one version, at its references, at the author's list on arXiv, at OpenCitations and Semantic Scholar, which list no work that cites it, at Crossref, and at Zenodo. We found no earlier solution. A general web search was refused, and OpenAlex answered only in part. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
