# Sharing risk: a Pareto optimal allocation that no weights support

Is every sharing of risk that cannot be improved for all the best one for some weights on the agents?

*Who asked.* Jean-Gabriel Lauzier, Liyuan Lin and Ruodu Wang, Risk sharing, measuring variability, and distortion riskmetrics, [arXiv 2302.04034](https://arxiv.org/abs/2302.04034), version 2 of 10 September 2025, published in Mathematical Finance 36(2), 2026, 330 to 351 ([10.1111/mafi.70007](https://doi.org/10.1111/mafi.70007)). On page 13 of version 2 they ask whether the Pareto optimality of $(X_1,\ldots,X_n)$ implies that there are weights for which it is the best allocation. They show this in three cases and write:

"However, we do not know whether this holds true for general distortion functions with $h_1(1)=\cdots=h_n(1)=0$; see also the discussion after Proposition 7."

Several agents share a total risk $X$. Each gets a part, and the parts add up to $X$. Agent $i$ measures the own part with a number $\rho_i$, the smaller the better. Here $\rho_i$ is a *distortion riskmetric*: it looks at the chance that the part is above each level, changes this chance by a function $h_i$ and adds up over all levels. If $h_i(1)=0$, a sure amount counts as zero, so $\rho_i$ measures only how much the part varies. An allocation is *Pareto optimal* if nobody can be made better off without making somebody else worse off. A usual way to find such allocations is to give each agent a weight and to make the weighted sum of the $\rho_i$ as small as possible. The question is whether this way finds all of them.

*The answer.* No. We give three agents and the total risk zero. Each agent takes the part zero, so nobody carries anything. This is Pareto optimal among all bounded allocations. But for all weights that are not negative and not all zero there is an allocation with a smaller weighted sum.

*What it means for prices and markets.* Weights on the agents are the usual tool for finding good ways to share risk, in insurance and between the desks of a bank. They also stand behind prices for risk, because the weights say how much a change for one agent is worth in terms of another. The example shows that for measures of variability of this general kind the tool can miss allocations that nobody could improve for all. Then there are no such prices that support the allocation. The measures in the example are made for the proof and are not in use anywhere.

*An example with invented figures.* This is the example of the theorem. The functions $h_i$ are $0$ at $0$ and at $1$, and $10000$ between, except at two points each: $h_1(\frac{1}{20})=\frac{1}{2}$ and $h_1(\frac{1}{10})=-1$, $h_2(\frac{3}{10})=\frac{1}{2}$ and $h_2(\frac{19}{20})=-2$, $h_3(\frac{7}{10})=-2$ and $h_3(\frac{9}{10})=1$. Consider two ways to share the total zero.

- *First.* Agent $1$ gets one euro in an event with the chance $\frac{1}{10}$, agent $2$ gets one euro in a larger event with the chance $\frac{3}{10}$, and agent $3$ pays both. The three measures are $-1$, $\frac{1}{2}$ and $-1$.
- *Second.* Agent $2$ pays one euro to agent $1$ in an event with the chance $\frac{1}{20}$. The three measures are $\frac{1}{2}$, $-2$ and $0$.

The first plus half of the second gives $-\frac{3}{4}$, $-\frac{1}{2}$ and $-1$, all better than zero. So for all weights one of the two is better than doing nothing. But the two cannot be carried out together with these values: the measures of a sum are not the sums of the measures. In fact no allocation at all is as good as zero for all three and better for one.

*The exact theorem.* Let $h$ be a function on $[0,1]$ of bounded variation with $h(0)=0$, and

$$
\rho_h(Y)=\int_0^\infty h(P(Y\gt x))dx+\int_{-\infty}^0\left(h(P(Y\gt x))-h(1)\right)dx
$$

for a bounded $Y$. Let the probability space be atomless, that is, let it carry a random variable with the uniform law. For the three functions $h_1,h_2,h_3$ above the allocation $(0,0,0)$ of the total risk $0$ is Pareto optimal among all allocations $(Y_1,Y_2,Y_3)$ of bounded parts with $Y_1+Y_2+Y_3=0$. For all $w_1,w_2,w_3\ge0$, not all zero, there is such an allocation with $w_1\rho_{h_1}(Y_1)+w_2\rho_{h_2}(Y_2)+w_3\rho_{h_3}(Y_3)\lt0$. As $\rho_h$ grows in proportion with $Y$, the weighted sum has no smallest value at all.

*What it does not say.* The example has three agents, the total risk zero and functions $h_i$ that jump. We do not say what happens with two agents or with continuous $h_i$. The three cases that the authors prove are not touched: when all $h_i(1)$ are positive or all are negative, when all agents use differences between quantiles, and when all $h_i$ are concave.

*Lean.* The theorem to read is `pareto_without_weights` in [Main.lean](Main.lean). Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/lauzier-lin-wang-pareto-weighted-sums/Main.lean`. The file defines $\rho_h$, allocations and Pareto optimality as in the paper. The theorem `pareto_without_weights_unit_interval` states the same for the interval $[0,1]$ with its length as the probability.

*Known before.* That a best allocation for positive weights is Pareto optimal is classical, and the paper has it as its Proposition 3. The authors also say, after Proposition 7, that the set of possible values need not be convex, so that the usual proof with a separating plane is not available. Ghossoub, Ren and Wang (arXiv 2612.25119, December 2026) show such a set that is not convex for increasing functions with $h(1)=1$ and limits on the allocations, which is another case.

*How we searched.* On 26 December 2026 we read the titles of the $18$ works that Semantic Scholar lists as citing the paper, searched the texts of $13$ papers on arXiv by the authors or citing it, and searched the web. A second search was made by an AI session that had no part in the solution. We found no earlier answer. Some gaps remain: the text in Mathematical Finance could not be opened, so we do not know whether the sentence stands there in the same words. Two papers on risk sharing with another measure were not searched, and OpenAlex was not read.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
