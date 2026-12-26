# Trading before the opening does not always have a linear equilibrium

Does trading before the opening always have a linear equilibrium when an insider takes part?

*Who asked.* Luis Angel Medrano and Xavier Vives, Strategic Behavior and Price Discovery, RAND Journal of Economics 32(2), 2001, pages 221 to 248. On page 229 they write:

"We conjecture that the linear equilibrium exists and is unique for all parameter configurations."

Before some exchanges open, orders are collected and trial prices are shown in several rounds. In each round the market may open, and only then do the orders count. Many small informed traders each know a little about the value. One insider knows it exactly and takes into account how the own orders move the price. The number $\mu$ is the share of the insider among the informed. Others trade for reasons of their own, and competitive market makers set the price from the sum of all orders. An equilibrium is linear if all orders and prices are linear in what each side knows.

*The answer.* Not always. With two rounds, a small chance of an early opening and competitive traders who are nearly risk neutral, there is no linear equilibrium. So the conjecture fails in its first half, existence. Whether there can be more than one linear equilibrium is not treated.

*What it means for prices and markets.* Models of this kind are used to say how much trial prices reveal and when an insider misleads the others. Such statements describe an equilibrium, so one has to know that there is one. Here is what goes wrong. Small traders who hardly mind risk trade a lot on what they know, and their orders move the price strongly. If the market will probably stay closed in the first round, the insider can place a false order there at little cost and trade on the wrong price later. For some chances of opening no price rule fits both sides: whatever rule the market makers use, the best replies of the traders do not lead back to it. This does not say that such a market breaks down. It says that this kind of equilibrium cannot describe it, and that a study which uses the model should check existence for its own numbers.

*An example with invented figures.* There are two rounds. Count in units in which the spread of the value at the start, the spread of the noise trade and the spread of the error in each small trader's signal are all one. Let the insider be a fifth of the informed, and let the aversion to risk of the small traders be $0.2$. If the market opens in the first round with a chance of $4$ percent, there is no linear equilibrium. With a chance of $1$ percent there is one, and with $10$ percent too. The gap reaches from about $1.5$ to about $6.7$ percent. These figures were computed and are not in Lean.

*The exact theorem.* Let $\tau_\theta$, $\tau_u$ and $\tau_\varepsilon$ be the precisions (one divided by the variance) of the value at the start, of the noise trade and of the small traders' signals. Let $\rho$ be the aversion to risk of the small traders and $\gamma$ the chance that the market opens in the first of two rounds. In the second it opens for certain. For

$$
\tau_\theta=\tau_u=\tau_\varepsilon=1,\qquad\rho=\frac{1}{100},\qquad\mu=\frac{1}{2},\qquad\gamma=\frac{1}{100}
$$

there are no numbers that satisfy the equations and the second-order conditions of a linear equilibrium in Proposition 1 of the article (page 228).

*What it does not say.* The authors base the conjecture on three cases, $\mu=0$, $\mu=1$, and two rounds with a chance of opening in the first that is close enough to zero, and on simulations. None of the three cases is contradicted. In the example above, too, there is an equilibrium again when the chance is small enough. Uniqueness, equilibria that are not linear and more than two rounds are not treated. With demand schedules, that is, orders that depend on the price, a linear equilibrium always exists (Proposition A1 of the article). Our result on the limit to what the price can learn, which has an entry of its own on this page, speaks of every linear equilibrium and is not touched.

*Lean.* The file is [Existence.lean](Existence.lean), and the theorem to read is `market_order_nonexistence`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/medrano-vives-existence/Existence.lean`. The file starts from the equations and the second-order conditions of Proposition 1. That these describe the trading game is the work of the authors and is not in the file. That the conditions can be met for other numbers is shown by the case `concreteEquilibrium2` in the file for the limit to what the price can learn.

*Known before.* The model, the equations, the conjecture and the three cases named above are the work of Medrano and Vives; the case $\mu=0$ goes back to Vives (1995). That a linear equilibrium can fail to exist is known for other models of trade with insiders: Yang and Zhu (2017) show it for a model of Madrigal (1996), and Huddart, Hughes and Levine (2001) for an insider who must publish each trade.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the article, at the draft of Chapter 9 of Information and Learning in Markets by Vives, at the titles and abstracts of the $85$ works that Semantic Scholar lists as citing the article, at Crossref, arXiv and Zenodo, and at older models of the same kind. We found no earlier report that existence fails. Not opened: the printed book by Vives (2008), two working papers of the article, Holden and Subrahmanyam (1994) and Takayama (2021). OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
