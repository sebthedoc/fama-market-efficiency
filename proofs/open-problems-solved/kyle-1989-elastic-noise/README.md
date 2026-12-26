# A little reaction to the price is enough for one equilibrium

Does a market of a few large traders settle if the other orders react a little to the price?

*Who asked.* Albert S. Kyle, Informed Speculation with Imperfect Competition, *Review of Economic Studies* 56(3), 1989, pages 317 to 355. We read the published version. On page 329 it says:

"We suspect (but do not prove in this paper) that with elastic noise trader demand (of the form $z-\varepsilon p$, $\varepsilon\gt 0$, $\varepsilon$ small), a unique symmetric linear equilibrium does exist."

*The answer.* Yes, and for every $\varepsilon\gt 0$, small or not, except with no informed trader and two or more uninformed ones who do not mind risk, where there is none.

*What it means for prices and markets.* A few large traders know that their orders move the price. Beside them there are orders that come for other reasons. If those orders do not react to the price at all, the large traders have only each other to trade against, and with very few of them it can happen that no set of rules fits together: each wants to react less to the price than the others do. The theorem says that a small reaction of the other orders is enough to end this. It is enough if a few buyers buy a little less when the price rises. Then there is one equilibrium of the simple kind and not several, so what the price tells about the value does not depend on habits. The one exception shows what is needed: two or more traders who know nothing of their own and do not mind risk would each want to react more to the price than all the others together. The model has one round of trading and normal chance.

*An example with invented figures.* One trader has news about the value, one has none, and neither minds risk. The value, the error of the news and the other orders have variance $1$, and the other orders fall by $1/2$ for each unit by which the price rises. All amounts are measured from what everybody expected. The only symmetric linear equilibrium is this: the informed trader buys half of its news minus the price, and the uninformed trader buys minus half the price. Suppose that the news is $2$, and that others would buy $2$ at the price $0$. The price is then $1.50$. The informed trader sells $0.50$, the uninformed trader sells $0.75$, and the others buy $1.25$. Both traders now expect the value to be $1$, and neither would gain in expectation by another amount. In the exception, with two uninformed traders who do not mind risk, each would want to react to the price by $1/2$ more than the other does. That cannot be true of both.

*The exact theorem.* The value $v$, the errors $e_1,\dots,e_N$ and the amount $z$ are normal and independent. The precisions (one over the variance) $\tau_v$ of $v$ and $\tau_e$ of each $e_n$ are positive, and so is the variance of $z$. The other orders are $z-\varepsilon p$ at the price $p$, with $\varepsilon\gt 0$. There are $N$ informed traders, who see $i_n=v+e_n$, and $M$ uninformed ones. Traders have constant absolute risk aversion, $\rho_I\ge 0$ for each informed and $\rho_U\ge 0$ for each uninformed trader, where $0$ means that risk does not matter. In a symmetric linear profile they buy

$$
X_n=\mu_I+\beta i_n-\gamma_I p,\qquad Y_m=\mu_U-\gamma_U p
$$

and the price makes all orders add up to zero. The total slope $N\gamma_I+M\gamma_U+\varepsilon$ must not be zero, nor what is left of it without one trader. Kyle names both as necessary. The profile is an equilibrium if each trader, for every news of its own and every curve of supply that the others leave to it, trades an amount that no other amount beats in expected utility, with the true chances given what it knows and with its own effect on the price taken into account. If a group is empty, its numbers are set to $0$.

If $N\ge 1$, or $M\le 1$, or $\rho_U\gt 0$, there is exactly one such equilibrium. If $N=0$, $M\ge 2$ and $\rho_U=0$, there is none.

*What it does not say.* It says nothing about rules that are not straight lines, nor about equilibria in which traders of one group use different rules. For orders that do not react to the price, Problem 9 answers the second question.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `KyleElastic.kyle_elastic_noise` and, for the exception, `KyleElastic.no_equilibrium_excluded`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/kyle-1989-elastic-noise/Main.lean`. Expected utility is an integral over the normal law there, and Lean also proves that the beliefs are the true conditional laws (`KyleElastic.belief_informed` and `KyleElastic.belief_uninformed`). One step is outside Lean: that a rule with the best amount in each case is best among all rules. It is Kyle's own Lemma 5.1. The figures of the example were computed apart from Lean, in exact fractions.

*Known before.* The model is Kyle's. Some cases were known. Vives (*Econometrica* 79(6), 2011) treats competing supply functions with demand that reacts to the price. As we read it, his Remark 7 gives existence for two informed traders who do not mind risk and no uninformed ones, and his Proposition 7 covers two or more uninformed traders who do mind risk, with no informed ones. For that case without private news there is also Klemperer and Meyer (*Econometrica* 57(6), 1989), which we know only from later papers. For a single trader facing a rising supply line the best rule is in Kyle's Lemma 5.1. Vives also writes that such a market does not break down, since there is always some reaction from demand.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They screened the $915$ works that Semantic Scholar lists as citing the paper, most of them by title or abstract only, opened the nearest ones, and searched the web by title, authors and topic. We found no earlier solution of the whole sentence. Not opened: Klemperer and Meyer (1989) in the original, Bernhardt and Hughson (1997) on a different game with market makers, and the full texts of most citing works. OpenAlex, the full-text search of arXiv and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md), in short form. An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
