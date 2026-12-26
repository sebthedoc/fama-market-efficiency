# After a fire sale the way back can end too low

Can a market climb back from a fire sale and still stop too low?

*Who asked.* Nils Bertschinger, Martin Hoefer, Simon Krogmann, Pascal Lenzner, Steffen Schuldenzucker and Lisa Wilhelmi, Equilibria and Convergence in Fire Sale Games, AAMAS 2023, pages 215 to 223. We read [arXiv 2206.14429](https://arxiv.org/abs/2206.14429), version 3 of 26 May 2023, page 9:

"We conjecture that there are fire sale games with two agents, for α = 1 and monotonic prices or α ∈ (0, 1) and convex prices, in which the best-response function is not continuous from below. Then given a state where all agents want to increase their strategies, sequential best-response dynamics might not reach an equilibrium in the limit."

The conference print was not open to us.

*The answer.* Yes, in both cases, and the way back does miss the equilibrium as they expected.

*What it means for prices and markets.* Funds that have borrowed may hold only so many risky assets for each unit of their own money. When a price falls, they must sell, and the sales push the price down further. Suppose that the sales stop and each fund wants to hold more again. Each one looks at what the other holds, moves up a little, and the other follows. The price rises with every step. One would expect this to go on until nobody wants to change. The theorem says that it need not: the steps can become smaller and smaller and lead to a state in which each fund, once there, would at once want to keep everything. In the example both funds would be better off at the top, and the top is an equilibrium too, but the steps never lead there. So a low price after a fire sale can last although every fund answers the others as well as it can. The model is a game of one period with made-up figures. It does not say how often this happens.

*An example with invented figures.* Two funds hold half of a security each. Each also has other risky assets worth $1$ and debts of $0.69$, and a seller bears half of the fall in price. The price is $1$ if nothing is sold. Risky assets may be at most twice the fund's own money. Each fund starts with $87$ percent of its holding kept and $13$ percent sold, and the price is $0.636$. The first fund's best answer is to keep $88$ percent. The second then keeps $88.67$ percent, the first $89.11$, the second $89.41$, and so on. The shares rise towards $90$ percent and the price towards $0.66$, and neither gets there. If both did keep $90$ percent, each would do best to keep all. If both keep all, the price is $1$, no fund wants to change, and each has $0.81$ of its own money instead of $0.6485$.

*The exact theorem.* Agent $i$ holds the share $x_{ij}$ of asset $j$ and keeps the part $y_i$ of all its holdings, with $y_i$ from $0$ to $1$. The price $p_j$ of asset $j$ is a continuous, strictly increasing function of the amount not sold, with price $0$ when all is sold, and $p_j(1)$ is the price before any sale. Write $p_j(y)$ for the price after the sales. With other assets $a_i^I\gt 0$ and debts $l_i\ge 0$, the risky assets, the money from sales and the own money of agent $i$ are

$$
a_i=a_i^I+y_i\sum_j x_{ij}p_j(y),\qquad \Delta_i=(1-y_i)\sum_j x_{ij}((1-\alpha)p_j(1)+\alpha p_j(y)),\qquad e_i=a_i+\Delta_i-l_i
$$

The number $\alpha$ says how much of the fall in price the seller bears. An agent who keeps anything must have $e_i\gt 0$ and $a_i/e_i\le\lambda$, where $\lambda\gt 1$ is the limit set by the rules. Among the allowed choices the agent takes the one with the highest $e_i$, and the largest $y_i$ if several are equally good. This is the best response.

There is a game of this kind with two agents and $\alpha=1$, and there is one with two agents, $\alpha=1/2$ and a convex price, such that in each of them:

- the best response of each agent is not continuous from below: along some rising sequence of states it does not tend to the best response at the limit;
- there is a start at which both agents want to increase their share, from which the agents, moving in turn and each time to their best response, come ever closer to a state that is not a Nash equilibrium.

*Remarks.* The conjecture asks for the existence of such games, so one $\alpha$ between $0$ and $1$ is enough. Other values are not treated. The game with $\alpha=1$ has a price that rises but is not convex, and there the price before any sale is $6/5$. The example above is the game with $\alpha=1/2$.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `FireSale.fire_sale_conjecture`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/fire-sale/Main.lean`. Lean checks both games and both statements about each of them, from the definitions above. The figures of the example, and that keeping all is an equilibrium, are not in the Lean file: they were computed in exact fractions over 3,001 possible shares.

*Known before.* The model, the results for best responses from above, and the conjecture are the work of the authors. In their own Example 1, with $\alpha=1$, the best response already jumps in this way, by our check. That example does not show steps that miss the equilibrium, and not the convex case. Besting, Hoefer and Huth ([arXiv 2602.16387](https://arxiv.org/abs/2602.16387), 2026) say for another model, clearing with costs of default, that going up step by step can fail when a rising map is not continuous from below.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They read versions 1 and 3 of the paper, four works that treat or cite it, and the lists of later works of some of the authors, and searched Zenodo, Crossref and the web by title, authors and topic. We found no earlier solution. Not everything was open to us: the conference print and one citing paper (Debt Transfers in Financial Networks, 2023) did not load, OpenAlex, dblp and the search of arXiv gave no answers on that day, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
