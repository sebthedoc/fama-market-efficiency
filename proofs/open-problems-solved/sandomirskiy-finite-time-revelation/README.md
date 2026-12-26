# Whoever knows more may have no best way to use it

If the game never ends, does the better informed player have a best way to play?

*Who asked.* Fedor Sandomirskiy, On repeated zero-sum games with incomplete information and asymptotically bounded values, [arXiv 1509.01727](https://arxiv.org/abs/1509.01727), version 2 of 12 September 2016, page 18, Section 5 (published in *Dynamic Games and Applications* 8, 2018):

"Do players have optimal strategies in $\Gamma_\infty$?"

He adds that Domansky (2007) gave a positive answer for certain games of trade, where the informed player tells all in finite time, and asks: "Do we have such a counterintuitive effect for all almost-fair piecewise games?" Here $\Gamma_\infty$ is the game without a last round.

*The answer.* Not always. In Example 1.2 of the paper, with its parameter $\alpha=1/2$, the informed player has no optimal strategy whenever the chance of state $1$ is above $0$ and at most one half. This answers the first question. The others stay open.

*What it means for prices and markets.* A trader who knows something has to choose how fast to use it. Fast use gives it away, slow use puts off the gain. In some models of a market there is a best plan, and by it all is told after finitely many deals. The theorem shows that this need not be so. In our game more patience always brings a little more, and only somebody who would wait for ever without gaining anything would miss nothing. So there is a best total that nobody reaches. Whoever looks for the optimal plan of an informed trader should first ask whether there is one.

*An example with invented figures.* This is the game of the theorem. Each player has two actions, and nothing is paid if they differ. If both play the first, the informed player gets $1$ in state $0$ and loses $1$ in state $1$. If both play the second, the informed player loses $1/2$ in state $0$ and gets $1/2$ in state $1$. State $1$ has the chance one third. By a plan made for $1$, $2$, $3$ or $4$ rounds the informed player can be sure of $1/6$, $1/4$, $7/24$ or $5/16$ in all. Each round more halves what is missing from $1/3$. But every single plan for the endless game leaves the other player a reply that keeps the total below $1/3$ by a fixed amount from some round on.

*The exact theorem.* State $1$ is drawn with probability $p$ and told to the first player only; both see all actions. For the game above:

- the value of a single round would be $0$ if nobody knew the state, for every $p$, and the second player gets by with two best replies (the game is almost-fair and piecewise);
- the greatest total that the first player can make sure of in $N$ rounds lies between $\min((1-2^{-N})p,1-p)$ and $\min(p,1-p)$, so its limit is $V_\infty(p)=\min(p,1-p)$;
- for every $p$ with $0\lt p\le 1/2$ and every strategy of the first player, the second has one strategy, a number $\delta\gt 0$ and a round $N_0$ such that the expected total after any $N\ge N_0$ rounds is at most $V_\infty(p)-\delta$.

The paper does not define how the endless game is paid. The third point holds for every usual way: the lower or upper limit of the totals, or a limit of their averages.

*What it does not say.* For $p\gt 1/2$ the informed player has an optimal strategy in this game (shown on paper). Whether the second player has one, whether an optimal strategy, if there is one, always tells all in finite time, and what $V_\infty$ looks like in general are not answered.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `sandomirskiy_ex12_no_optimal_strategy1`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/sandomirskiy-finite-time-revelation/Main.lean`.

*Known before.* The question and the class of games are the work of the author. The game and the solution of its versions with finitely many rounds are due to Domansky and Kreps ("Eventually revealing" repeated games with incomplete information, *International Journal of Game Theory* 23, 1994). We have not read that article: we found no open copy. Its abstract speaks of games with finitely many rounds only.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions on arXiv, at the page of the author, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the article of 1994 and the text of the journal of 2018. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
