# To decide whether a fire sale comes to rest is NP-hard

How much computation does it take to decide whether a fire sale comes to rest?

*Who asked.* Nils Bertschinger, Martin Hoefer, Simon Krogmann, Pascal Lenzner, Steffen Schuldenzucker and Lisa Wilhelmi, Equilibria and Convergence in Fire Sale Games, [arXiv 2206.14429](https://arxiv.org/abs/2206.14429), version 3 of 26 May 2023, Section 7, page 19:

"For α ∈ (0, 1) and concave price impact, an equilibrium need not exist. It is an interesting open problem to study the computational complexity of deciding existence of equilibria in a given fire sale game."

Funds that have borrowed may hold only so many risky assets for each unit of their own money. Each fund chooses which part of its assets to keep. Sales push prices down, and that touches the other funds. The number $\alpha$ says at which price a seller sells: at the price before the sales if it is $0$, at the price after them if it is $1$, and at a mix in between. In a pure Nash equilibrium no fund gains by selling more or less.

*The answer.* Solved in part. Deciding whether a fire sale game with concave price impact has a pure Nash equilibrium is NP-hard, already for one fixed $\alpha$ in $(0,1)$ and one fixed leverage cap. The exact complexity class remains open. NP-hard means that a quick method for all such games would also give a quick method for thousands of other problems, such as making timetables, for which nobody has found one.

*What it means for prices and markets.* A supervisor who knows every balance sheet may want to compute where a fire sale ends. The answer says that even with full data there is no quick method that works for all cases, unless one exists for all these other problems too. Already the first question, whether there is a state of rest at all, has this difficulty. It is a statement about the most involved networks of holdings. A given market of a few large funds can still be worked out.

*An example with invented figures.* This is a part of the game in the proof, in millions of euros. Fund P has other assets of $750$, debts of $600$, all of a small asset worth $10$ and half of a large asset worth $1000$. Fund Q has other assets of $11850$, debts of $11000$, a fifth of the large asset and all of an asset worth $10000$. Three other funds hold the remaining $30$ percent of the large asset. Suppose that these three sell. If Q sells all, P does better to keep all. If P keeps all, Q does better to keep all. If Q keeps all, P does better to sell, and if P sells, Q does better to sell. So the two chase each other and never rest. If at least one of the three others keeps $72.5$ percent of its assets, the chase ends: P sells all, Q keeps all, and neither wants to change. In the proof each of the three stands for one part of a condition such as "this or that or a third", and the market can rest only if all conditions are met at once.

*The exact theorem.* Fund $i$ holds the share $x_{ij}$ of asset $j$ and keeps the part $y_i$ of all its holdings, from $0$ to $1$. Let $X_j=\sum_i y_ix_{ij}$. With other assets $a_i^I$ and debts $l_i$,

$$
a_i=a_i^I+y_i\sum_j x_{ij}p_j(X_j),\qquad e_i=a_i+(1-y_i)\sum_j x_{ij}\left((1-\alpha)p_j(1)+\alpha p_j(X_j)\right)-l_i.
$$

A fund with $y_i\gt0$ must have $e_i\gt0$ and $a_i/e_i\le\lambda$, and its utility is $e_i$. Take $\alpha=\frac{1}{100000}$ and $\lambda=2$. For each formula with $n$ yes-or-no variables and $m$ conditions, each of three different parts, there is a game with $2n+2m$ funds, $3n+3m$ assets and prices that are increasing, concave and piecewise linear, such that the formula can be satisfied exactly when the game has a pure Nash equilibrium.

*What it does not say.* The result is for one value of $\alpha$ and one leverage cap, not for all. It says nothing about equilibria in which funds choose at random. Which complexity class describes the problem exactly remains open.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `sat_iff_reductionGame_nash`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/bertschinger-2023-fire-sale-existence-complexity/Main.lean`. Lean proves that a 3-SAT formula is satisfiable exactly when the constructed game has an equilibrium. That the construction has polynomial size is shown on paper, and the hardness of 3-SAT is a known theorem, cited.

*Known before.* The model and the fact that an equilibrium need not exist for such $\alpha$ and concave prices are the work of the authors. That 3-SAT is NP-hard is due to Cook (1971) and Karp (1972). New is the game that carries a formula. Another question of the same section, on funds that choose which asset to sell, is treated in the entry on fire sales that never come to rest.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at its references, at Crossref, at OpenCitations, which lists no work that cites it, at four works that Semantic Scholar lists as citing it, and at Zenodo. We found no earlier solution. A general web search on the same day showed only the authors' paper and neighboring work, and no result on how much computation the question of existence needs. OpenAlex, Google Scholar and the text in the proceedings were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
