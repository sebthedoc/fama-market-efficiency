# Arbitrage under an uncertain supply shock can have two equilibria

When arbitrageurs with little capital face an uncertain supply, is there one equilibrium?

*Who asked.* Denis Gromb and Dimitri Vayanos, Equilibrium and welfare in markets with financially constrained arbitrageurs, Journal of Financial Economics 66, 2002, 361 to 407 ([10.1016/S0304-405X(02)00228-3](https://doi.org/10.1016/S0304-405X%2802%2900228-3)). In the authors' version (LSE eprint 448), at the end of Section 3.2 on page 17, they write:

"In the uncertainty case, we have not shown existence or uniqueness of the equilibrium. In our numerical solutions, however, we have always been able to find an equilibrium, and this equilibrium seems to be unique."

Two assets $A$ and $B$ pay the same, but they are traded in separate markets, and most investors can use only one of the two. In one market investors want to sell because of a *supply shock*, a risk they already carry. In the other market they want to buy for the opposite reason. So $A$ is cheap and $B$ is dear. Arbitrageurs can trade in both. They buy $A$, sell $B$ and wait for the gap to close. But each position needs its own collateral, so their wealth limits how much they can hold. In the *uncertainty case* nobody knows in the starting period how large the supply shock of the next period will be. If it is large, the gap widens, and the arbitrageurs lose at first.

*The answer.* The equilibrium need not be unique. There is a market with two equilibria. This half is checked by Lean. An equilibrium always exists. This half is proved on paper, was read by two AI sessions that did not write it, and is not in Lean.

*What it means for prices and markets.* The size of a price gap between two equal assets is often read as a measure of how scarce arbitrage capital is. In our example the capital, the investors and the possible shocks are the same in both equilibria, and yet the gap at the start is more than four times as wide in one as in the other. In both, the investors trade more than their present shock asks for, because a much larger one may come. If the arbitrageurs take a moderate position, the investors have covered less of that risk in advance and accept a wide gap to cover it. If the arbitrageurs take a large one, the investors have covered more, and only a narrow gap is acceptable to them. Each of the two is consistent with itself. That the arbitrageurs accept both depends on how they value wealth in good and bad outcomes, and we chose this for the example. We do not say that real markets are of this kind.

*An example with invented figures.* This is the market of the theorem. There are two periods of trade, now and next, and then the assets pay. Read the amounts as euros and the positions as units. Arbitrageurs start with about $18.18$. The supply shock is $3$ now. Next period it will be $17$ with a chance of about $77$ percent and $1$ otherwise. The news in a period moves the value of the assets by $1$ up or down.

| | Careful | Bold |
|---|---|---|
| Position of the arbitrageurs now | $4$ | $6$ |
| Price gap between $B$ and $A$ now | $0.42$ | $0.09$ |
| Price gap next period, large shock | $0.81$ | $1.04$ |
| Their wealth next period, large shock | $16.6$ | $12.5$ |
| Their wealth at the end, large shock | $28$ | $26$ |
| Their wealth at the end, small shock | $19.87$ | $18.73$ |

If the shock is large, the gap widens and the arbitrageurs lose. But then they earn more on what they have left, since the wide gap is sure to close at the end. If the shock is small, the gap closes at once.

*The exact theorem.* Take the equations (6), (11), (13), (14) and (16) to (19), by which the paper characterizes an equilibrium in the uncertainty case. Let there be two trading periods ($T=2$), arbitrageurs of measure $1$, news of $+1$ or $-1$ with probability $\frac{1}{2}$ each, and a supply shock that takes two positive values in the second period. Then there are a risk aversion of the investors, a starting wealth, supply shocks, probabilities and a utility function $U$ of the arbitrageurs, increasing, strictly concave and differentiable, for which the equations have two solutions. In one the arbitrageurs hold $4$ units in the first period and in the other $6$.

On paper only: for every $T\ge2$, every symmetric news with bounded support, every supply shock in the second period with values in a bounded closed set of positive numbers, and every $U$ that is increasing, concave and continuously differentiable for positive wealth, there is an equilibrium.

*What it does not say.* The utility $U$ was built for the example. For utilities of the power kind, which are the usual ones, a search through $5{,}560$ random markets with two periods found no second equilibrium. So the authors' experience with their numerical solutions is not contradicted. Whether the equilibrium is unique for power utilities is not settled. In the Lean example the news and the shock take two values each, while the paper describes their range as an interval. We show on paper that two equilibria remain when both can take every value in an interval, if most of the probability stays near the two values and $U$ is changed a little. An exact example with more than two trading periods is not given.

*Lean.* The theorem to read is `GrombVayanos.not_unique` in [Main.lean](Main.lean). Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/gromb-vayanos-2002-uncertainty/Main.lean`. The file starts from the equations of the paper. That these describe the best choices of investors and arbitrageurs is the work of the authors. For our example a small program also compared the choices with others that the agents could make, and found none that is better. Existence and the version with intervals are not in Lean.

*Known before.* The model and the equations are from Gromb and Vayanos. When the supply shock is known in advance, they show that the equilibrium exists and is unique (Proposition 1), and our proofs use this from the second period on. That margins and losses of wealth can lead to several equilibria is known in other models, for example from Brunnermeier and Pedersen (2009). The existence proof rests on Kakutani's fixed point theorem.

*How we searched.* On 26 December 2026 we looked through the $1{,}143$ titles that Semantic Scholar lists as citing the paper, and read or searched later papers of the authors on arbitrage and two works on several equilibria in related models, by Hugonnier and by Zhang. We also searched Zenodo and the web. A second search was made by an AI session that had no part in the solution. We found no earlier answer. Some gaps remain. The publisher's print was not read, so the quote is from the authors' version, and two author copies agree in it. The first working papers of Hugonnier and Zhang were not opened, only later versions. OpenAlex was not read and Google Scholar was not used.

*The proof.* Both halves are written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words and checked the paper proof of existence. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
