# A longer trial phase does not remove the error when an insider takes part

Does a longer trial phase before the opening bring the price to the true value when an insider takes part?

*Who asked.* Luis Angel Medrano and Xavier Vives, Strategic Behavior and Price Discovery, RAND Journal of Economics 32(2), 2001, pages 221 to 248. On page 243, after the case in which the insider is the only informed trader ($\mu=1$), they write:

"Our simulations support the conjecture that this is also the case when µ > 0."

Vives states it again in Information and Learning in Markets, Chapter 9, draft of December 2009, page 34:

"Further simulations support the conjecture that for µ > 0, as in the case of a monopolistic insider (µ = 1), for any given γ there is an upper bound for the price precision τ, no matter the length T of the horizon."

Before some exchanges open, orders are collected and trial prices are shown in several rounds. In each round the market may open, and only then do the orders count. In the model many small informed traders each know a little, and one insider knows the value. The number $\mu$ is the share of the insider among the informed. The precision of the price is one divided by the variance of the value that is left when the prices are known. The chance of opening in round $t$ of $T$, if the market has not opened before, is $\gamma^{T-t}$.

*The answer.* The conjecture is true for every linear equilibrium with market orders. For given $\gamma$ and given values of the other parameters, one bound holds for every number of rounds, and even for every size of the insider. The same bound also holds when traders submit demand schedules, that is, orders that depend on the price. The authors state this on page 243 without proof; it is proved here.

*What it means for prices and markets.* Without an insider the trial prices come as near to the true value as one likes if there are enough rounds. With an insider they do not. The insider earns from what the price does not yet show. In the early rounds, when the market will hardly open, the insider can place orders against the others, which cost nothing if the market stays closed, and so hide what they reveal. Only close to the opening does the price learn, and by then few rounds are left. So a longer trial phase is no remedy. What counts is how likely it is that the orders become real. A very small insider is also not close to none: the insider is small as a share of the traders, but the size of the orders is not limited.

*An example with invented figures.* Before the first round the value has a spread (standard deviation) of $10$ euros around the price. All parameters of the model are set to one in these units, and $\gamma=0.3$. Without an insider the error of the last price has a spread of $4.17$ euros after $6$ rounds, $2.26$ after $20$ and $1.00$ after $100$. If half of the informed are the insider, it is $5.41$ euros after $6$ rounds, and still $5.41$ after $20$ and after $100$. In the case of $20$ rounds almost nothing is learned in the first sixteen. With an insider of only one percent it stays at $4.03$ euros. With demand schedules and half of the informed as the insider, it is $3.48$ euros after $6$ rounds and after $20$.

*The exact theorem.* The value has precision $\tau_\theta$ at the start, the noise trade in each round $\tau_u$, and the signals of the small traders $\tau_\varepsilon$. Their aversion to risk is $\rho$. All four are positive. Let $\tau_T$ be the precision of the price in the last round. Then for each $\gamma$ between $0$ and $1$ there is a number $C$, which depends only on $\gamma$ and these four, such that

$$
\frac{\tau_T}{\tau_\theta}\le C
$$

for every number of rounds $T\ge 1$, every $\mu$ with $0\lt\mu\le 1$ and every linear equilibrium. The precision rises from round to round, so the bound holds in all rounds. The same statement holds, with another $C$, for every linear equilibrium with demand schedules (Proposition A1 of the article).

*What it does not say.* With market orders, linear equilibria are those of Proposition 9.3 in the chapter by Vives. The bound speaks of every linear equilibrium, but with market orders there is not always one. For some values of the parameters none exists, already with two rounds; this has an entry of its own on this page. With demand schedules one always exists. The authors state this, and that it is the only one, in Proposition A1, with the proof on request; that result is theirs. The bound for demand schedules is not one of their conjectures. The bounds can be very large when $\gamma$ is close to one.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `precision_uniform_bound`. The case of demand schedules is in [Demand.lean](Demand.lean), theorem `demand_precision_uniform_bound`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/medrano-vives-precision-bound/Main.lean`. The same holds for the second file. The files start from the equations and the second-order conditions of Proposition 9.3 and of Proposition A1. That these describe the trading game is the work of the authors and is not in the files. Lean also proves that an equilibrium with demand schedules exists (`demand_equilibrium_exists`), which the authors state with the proof on request. A case with two rounds in exact fractions (`concreteEquilibrium2`) shows that the conditions for market orders can be met.

*Known before.* The model, the equations and the conjecture are the work of Medrano and Vives. For an insider who is the only informed trader, $\mu=1$, they prove the bound (Corollary 2). For no insider, $\mu=0$, the precision grows without limit (Vives, 1995). The insider who trades slowly to hide what is known goes back to Kyle (1985).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the article, at the draft chapter, at the lists of citing works in OpenCitations and Semantic Scholar, at Crossref and Zenodo, and at the web by authors and topic. We found no earlier solution. Not opened: the printed book (Princeton University Press, 2008) and two working papers of the article. Some records of citing works did not load. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
