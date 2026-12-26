# Fire sales that never come to rest

Do fire sales come to rest when each fund chooses which assets to sell?

*Who asked.* Nils Bertschinger, Martin Hoefer, Simon Krogmann, Pascal Lenzner, Steffen Schuldenzucker and Lisa Wilhelmi, Equilibria and Convergence in Fire Sale Games, [arXiv 2206.14429](https://arxiv.org/abs/2206.14429), version 3 of 26 May 2023, Section 7, page 19:

"Another open problem is characterizing existence and computation of equilibria for non-even sales."

Funds that have borrowed may hold only so many risky assets for each unit of their own money. Sales push prices down, and that touches the other funds. In the main model of the paper a fund sells the same part of everything it holds. Sales are non-even if it may sell more of one asset and less of another.

*The answer.* An equilibrium need not exist. We give a game with two funds and two assets in which, whatever the two do, at least one of them wants to change. The seller receives the price after the sale, and prices are proportional to the amount not sold. For even sales under the same conditions the paper proves that there always is an equilibrium. The rest of the question stays open: which games have an equilibrium, and how to find it.

*What it means for prices and markets.* In a fire sale one looks for the state in which the selling stops, and reads the price from it. The theorem says that such a state may be missing as soon as funds can choose what to sell. In the example the reason is that one fund moves between two assets. When the other fund stays in the shared asset, its price is higher, and the first fund sells more of it and keeps more of the other asset. That lowers the shared price, and the other fund must leave. When it has left, the first fund goes back, and the price that this gives draws the other in again. So a price can go on moving although no news comes and every fund answers the other as well as it can. How fast real funds would go round is not part of the model.

*An example with invented figures.* This is the game of the proof, in millions of euros. Fund 1 holds half of asset A and all of asset B, other assets worth $404$, and debts of $360$. Fund 2 holds the other half of A, other assets worth $1$, and debts of about $1.383$. If nothing is sold, all of A is worth $4$ and all of B $400$. Risky assets may be at most $1.8$ times a fund's own money, and at first both funds are above that. Suppose that fund 2 has sold all its A. Then fund 1 does best to keep $90.5$ percent of its A and of its B. The price of A is now $1.81$. Fund 2 answers by keeping $82.1$ percent, and the price becomes $3.45$. Now fund 1 does best to keep only $53.7$ percent of its A but $94.8$ percent of its B, and the price of A falls to $2.72$. Fund 2 has risky assets of $2.17$ times its own money and can meet the limit only by selling all. The price falls to $1.08$, fund 1 goes back to $90.5$ percent, and the round begins again.

*The exact theorem.* Agent $i$ holds the share $x_{ij}$ of asset $j$ and keeps the part $y_{ij}$ of it, any number from $0$ to $1$, chosen for each asset by itself. The amount not sold is $X_j=\sum_i y_{ij}x_{ij}$. With other assets $a_i^I$ and debts $l_i$, the risky assets, the money from sales and the own money are

$$
a_i=a_i^I+\sum_j y_{ij}x_{ij}p_j(X_j),\qquad \Delta_i=\sum_j(1-y_{ij})x_{ij}p_j(X_j),\qquad e_i=a_i+\Delta_i-l_i
$$

An agent who keeps any part of any asset must have $e_i\gt 0$ and $a_i/e_i\le\lambda$. Otherwise the utility is minus infinity. In all other cases it is $e_i$. Take $\lambda=9/5$, the prices $p_1(X)=4X$ and $p_2(X)=400X$, and

- agent 1 with $a_1^I=404$, $l_1=360$, $x_{11}=1/2$, $x_{12}=1$;
- agent 2 with $a_2^I=1$, $l_2=83/60$, $x_{21}=1/2$, $x_{22}=0$.

This game meets all conditions of the paper, and it has no pure Nash equilibrium: for every choice of all $y_{ij}$, some agent has another choice with strictly higher utility.

*What it does not say.* Pure means that each fund chooses a fixed plan. Plans that use chance are not considered, neither in the paper nor here. One game is enough to show that an equilibrium can be missing, but it does not tell how common this is. Which games have an equilibrium, and how long it takes to decide this or to find one, is not answered.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `non_even_linear_alpha_one_no_nash_exists` and `ceGame_no_nash`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/bertschinger-2023-fire-sale-non-even-sales/Main.lean`. The conditions on the game are checked in the file too. In the file the agents and the assets have the numbers 0 and 1. The round of the example is not in it: we computed that by itself.

*Known before.* The model, for even and for non-even sales, is the work of the authors. For even sales in which the seller receives the price after the sale they prove that equilibria exist and are ordered (Theorem 1). For non-even sales they show that a fund may answer more selling by keeping more of one asset (Proposition 10), that the best state for all need not be an equilibrium (Proposition 11), and that improving steps can go in a circle (Example 4). A circle of improving steps does not yet mean that no equilibrium exists. That equilibria can be missing for even sales, when the seller does not bear the whole fall and the price impact is concave, is theirs as well. Earlier games of forced selling are those of Braouezec and Wagalath (2019) and Banerjee and Feinstein (2021).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at the lists of citing works in Crossref and OpenCitations, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the conference print. OpenAlex, Semantic Scholar and Google Scholar were not used in the second search.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
