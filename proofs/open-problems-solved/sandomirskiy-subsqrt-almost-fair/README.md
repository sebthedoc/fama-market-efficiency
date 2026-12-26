# A profit from knowing more that grows like a logarithm

Can the profit from knowing more grow for ever, but more slowly than the square root of time?

*Who asked.* Fedor Sandomirskiy, On repeated zero-sum games with incomplete information and asymptotically bounded values, [arXiv 1509.01727](https://arxiv.org/abs/1509.01727), version 2 of 12 September 2016, page 18, Section 5 (published in *Dynamic Games and Applications* 8, 2018):

"The role of uniqueness assumption in Theorem 2.2 should be clarified. For example, are there any almost-fair games with $V_N$ growing to infinity but slower than $\sqrt{N}$?"

The question after this one is answered in an entry of its own.

*The answer.* Yes: there is such a game, with two states, four actions for one player and three for the other.

*What it means for prices and markets.* One trader knows what a thing is worth, the other does not, and they deal again and again. How much can the first one earn in all? The author's two theorems give two cases. In some games the total stays below a fixed amount however long they deal. In others it grows like the square root of the number of deals: four times as many deals bring twice the profit. The theorem shows a third case. The total has no bound, but it grows so slowly that each doubling of the number of deals adds about the same amount again. So one cannot conclude from a profit without bound that it follows the square root.

*An example with invented figures.* This is the game itself. In state $0$ the four actions of the informed player earn $(0,-1,0)$, $(0,1,-1)$, $(0,0,1)$ and $(0,0,0)$ against the three actions of the other; in state $1$ they earn $(1,0,1)$, $(-1,0,-2)$, $(0,-1,1)$ and $(0,0,0)$. Both states are equally likely. By our computation the informed player can make sure of about $0.50$, $0.63$, $0.76$, $0.89$ and $1.02$ in all in games of $4$, $8$, $16$, $32$ and $64$ rounds. Each doubling adds about $0.13$. A profit that follows the square root would have grown fourfold from $4$ to $64$ rounds, and this one doubles.

*The exact theorem.* A state is drawn, state $1$ with probability $p$, and told to the first player only. Then $N$ rounds are played with the payoffs above, and both see all actions. Let $V_N(p)$ be the greatest total that the first player can make sure of on average. For this game:

- if nobody knew the state, a single round would be worth $0$ for every $p$ (the game is almost-fair);
- for every $p$ strictly between $0$ and $1$, $V_N(p)$ grows without bound and $V_N(p)/\sqrt{N}$ goes to $0$.

The lemmas give the rate: $V_N(p)\le 8\ln N+26$, and $V_N(p)$ is at least a positive multiple of $\ln N$, which depends on $p$, less a constant.

*What it does not say.* Theorem 2.2 of the author is not contradicted, since it assumes that the uninformed player has only one best reply, and here there are many. Which rates of growth are possible in all is not answered.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `sandomirskiy_subsqrt_almost_fair`; the rates are in `gameValue_le_log` and `gameValue_ge_log_at_64`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/sandomirskiy-subsqrt-almost-fair/Main.lean`. That $V_N(p)$ is also the least that the second player can hold the first one to follows from theorems of Kuhn and von Neumann, as the paper says; this step is not in Lean. The figures of the example were computed apart from Lean.

*Known before.* The model and the two theorems on bounded profit and on growth like $\sqrt{N}$ are the work of the author. Games with either behavior have been studied since Zamir (1971), and in markets by De Meyer and Saley (2003), De Meyer and Marino (2005) and Domansky (2007).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions on arXiv, at the page of the author, at Zenodo, and at the web by title, author and topic. We found no earlier solution. Not opened: the text of the journal, and a work of Kreps of 2019 on repeated games. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
