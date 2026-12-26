# Low and high equilibrium without a common starting point

Do two ordered equilibria always have a common starting point?

*Who asked.* Philip R. Neary, On the equilibrium lattice of supermodular games, [arXiv 2611.24614](https://arxiv.org/abs/2611.24614), version 1 of 18 November 2026, page 8, footnote 4, on Theorem 2:

"The proof explicitly relies on the fact each player has only two actions. Whether the result extends to supermodular games with larger, totally ordered action sets is an open question."

Theorem 2 takes any two equilibria, one below the other. It says that there is a starting point from which downward adjustment alone ends at the lower one, and upward adjustment alone at the higher one.

*The answer.* It does not extend. A game with three players and three actions each has no such starting point for its lowest and its highest equilibrium.

*What it means for prices and markets.* In a bank run, in lending in a slump, or in the choice of a trading platform, each does more if the others do more. Such situations can settle low or high. With two actions, to stay or to leave, the theorem of the author says that a low and a high outcome always share a tipping state: from there, fear alone leads to the one and confidence alone to the other. With a middle action this can fail. The middle can hold the players fast, so that every state is cut off from one of the two extremes.

*An example with invented figures.* This is the game of the theorem in words. Three banks choose to lend nothing, some or much. A bank wants to lend nothing if both others lend nothing, much if both others lend much, and some in every other case. There are three equilibria: all nothing, all some, all much. Let the first lend nothing, the second some and the third much. If banks may only cut, the third goes down to some, and that is the end. If they may only expand, the first goes up to some, and that is the end. Neither extreme is reached. The same holds in some way for each of the $27$ states: if at most one bank lends much, expansion never leads to all much, and if at least two banks lend something, cuts never lead to all nothing. One of the two is always the case.

*The exact theorem.* The actions are $0,1,2$. Let $B(a,b)$ be $0$ if $a=b=0$, $2$ if $a=b=2$, and $1$ otherwise. Player $i$ gets

$$
u_i(x)=2x_iB(x_j,x_k)-x_i^2+4x_jx_k ,
$$

where $j$ and $k$ are the other two. The game is supermodular, each best response is unique and does not fall when others go up, and $(0,0,0)$ and $(2,2,2)$ are equilibria. There is no state from which a downward path leads to $(0,0,0)$ and an upward path to $(2,2,2)$. This holds for each way to read "adjustment": one player at a time jumps to the best response, one at a time takes any better action in the given direction, or all move at once. A weaker conclusion that the paper draws, that the least and the greatest equilibrium within reach of some state are the two given ones, fails as well.

*What it does not say.* It does not say for which games with more actions the result does hold, nor that three players are needed. For two players we only have a search by computer with up to four actions, which found no such game.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `NearyCounterexample.neary_2026_footnote4_counterexample`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/neary-equilibrium-intervals/Main.lean`. The file needs no part of Mathlib.

*Known before.* The setting and the theorem for two actions are the work of the author. That monotone adjustment in such games comes to rest is classical.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at arXiv (there is one version), at the page of the author, at the one work that Semantic Scholar lists as citing the paper, at related work on such games, and at the web by title, author and topic. We found no earlier solution. An article of Kukushkin, Takahashi and Yamamori (*International Journal of Game Theory* 33, 2005, pages 229 to 238) could not be opened. Its abstract is about paths of improvement that lead to an equilibrium. Older books and articles behind a paywall were not opened either, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
