# The better informed can be held to a bounded profit in more games

When is the profit from knowing more bounded, however long one trades?

*Who asked.* Fedor Sandomirskiy, On repeated zero-sum games with incomplete information and asymptotically bounded values, [arXiv 1509.01727](https://arxiv.org/abs/1509.01727), version 2 of 12 September 2016, page 18, Section 5 (published in *Dynamic Games and Applications* 8, 2018):

"The role of uniqueness assumption in Theorem 2.2 should be clarified. For example, are there any almost-fair games with $V_N$ growing to infinity but slower than $\sqrt{N}$? Does there exist a non-piecewise almost-fair game with bounded values?"

Remark 2.3 says: "We expect that the piecewise property is a criterion, but the role of uniqueness assumption in Theorem 2.2 remains a question for future research."

*The answer.* We answer the last question: yes, there is such a game, with two states, three actions for one player and two for the other. So the expectation in Remark 2.3 does not hold. The question before it, about values that grow more slowly than $\sqrt{N}$, is answered in an entry of its own.

*What it means for prices and markets.* A trader who knows more deals again and again with one who does not. Each deal gives away a little of what the first one knows. How much can this trader earn in all? In many games the total grows without end, like the square root of the number of deals. In some it stays below a fixed amount however long they deal, for example when prices can move only in fixed steps. The author showed that it stays bounded if the uninformed side gets by with finitely many ways of playing, whatever it believes. The theorem shows that this is not needed. In our game the uninformed side must tune its play ever more finely as one state gets less and less likely, and still loses at most a fixed amount.

*An example with invented figures.* This is the game itself. There are two states, and only the first player knows which one holds. In state $0$ the three actions of the first player earn $(0,0)$, $(0,-1)$ and $(0,1)$ against the two actions of the second; in state $1$ they earn $(0,0)$, $(1,0)$ and $(-2,-1)$. If the second player gives state $1$ the chance $t$, they are safe in a single round exactly if they play their second action with a chance between $t$ and $2t$. As $t$ gets small, no finite list of chances always has one in that range. But if they always play it with chance $3t/2$ and bring $t$ up to date after every round, the first player can earn at most $10/e\approx 3.68$ in all, however long they play. By our computation the best that the first player can do against this is about $0.9$ in $40$ rounds.

*The exact theorem.* A state is drawn with known chances and told to the first player only. Then $N$ rounds are played, each with the payoffs above, and both see all actions. For this game:

- if nobody knew the state, a single round would be worth $0$ for every chance of the states (the game is almost-fair);
- no choice of best replies of the second player in that single round, one for every chance of the states, uses only finitely many mixed actions (the game is not piecewise);
- for every $N$ and every chance of the states, the first player can make sure of at least $0$ in total, and against every strategy of the first player the second has one that keeps the total at most $4$.

*What it does not say.* Finitely many ways of playing fail only when one state is nearly certain; away from that corner they are enough. Theorem 2.2 of the author is not contradicted, since it assumes that the second player has only one best reply, and here there is a whole range.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `sandomirskiy_nonpiecewise_bounded`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/sandomirskiy-nonpiecewise-bounded/Main.lean`. That the bound in the third point is a bound for the value of the game follows from theorems of Kuhn and von Neumann, as the paper says; this step is not in Lean. The figure $0.9$ was computed apart from Lean.

*Known before.* The model, the theorem on games with finitely many ways of playing and the theorem on growth like $\sqrt{N}$ are the work of the author. Markets with fixed price steps in which the profit stays bounded go back to De Meyer and Marino (2005).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions on arXiv, at Zenodo, at related work on such games, and at the web by title, author and topic. We found no earlier solution. The text of the journal was not opened. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
