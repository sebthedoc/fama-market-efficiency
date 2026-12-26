# News through two mediators can need infinitely many signals

Are finitely many signals always enough when news passes through two mediators?

*Who asked.* Itai Arieli, Yakov Babichenko and Fedor Sandomirskiy, Bayesian Persuasion with Mediators, [arXiv 2203.04285](https://arxiv.org/abs/2203.04285), version 2 of 11 September 2022, Section 5, page 17, among the open problems:

"What is the minimal number of signals sufficient for optimal persuasion with $n\ge2$ mediators? We do not know even whether a finite number of signals is sufficient for two mediators and a binary state."

A sender knows whether an asset is good or bad and decides beforehand what to report in each case. The report goes to a first mediator, from there to a second, and then to a receiver, who acts on it. Each mediator has interests of its own and may pass on less than it got, but cannot add anything. What the receiver finally learns is a belief $q$, the chance that the asset is good. All payoffs are functions of $q$. With one mediator, as many signals as states are enough, as the authors show.

*The answer.* Not always. We give payoffs and a starting belief for which the best outcome of the sender uses infinitely many different beliefs, and every feasible outcome with finitely many beliefs is strictly worse for the sender. So for two mediators no finite number is enough in all cases. The proof uses the authors' own description of what the sender can achieve (their Theorem 4.2).

*What it means for prices and markets.* News about a firm often passes through several hands, such as an analyst and then a broker, before a buyer sees it. Ratings and recommendations come on a scale with a few steps. With one intermediary a scale with as many steps as there are states costs the sender nothing. With two, a finite scale can cost something, however fine it is. The reason lies with the first intermediary. It could hold back a part of the news, and what the second would then let pass depends on which reports are still in use. Each new report near the end of the scale removes one more such temptation, and in the example there are infinitely many of them. We do not say how much is lost with a long but finite scale.

*An example with invented figures.* An asset is good with a chance of $15$ percent. In the best outcome for the sender, the buyer learns with a chance of $73.17$ percent that it is certainly bad, and with $21.83$ percent that the chances are even. In the other $5$ percent of cases the buyer holds a high belief: $85$ percent with a chance of $2.5$ percent, $80$ with $1.25$, $77.5$ with $0.625$, and so on. Each time the chance and the distance to $75$ percent are cut in half, without end.

Now stop the list at $80$ percent, and let the chances of $0$ and $50$ percent be $72.5$ and $23.75$ percent, so that the mean stays at $15$. Count the payoff of the first mediator in millions of euros. If it passes everything on, it gets $281.25$ euros in the mean. If it pools all cases of $50$ percent with a part of those of $0$ into one report of $27.8$ percent, it gets $285.71$ euros, and the second mediator lets this pass. So the shortened list does not reach the buyer as planned. In the full list the reports below $80$ percent bring the first mediator just these $4.46$ euros, and the pooled report would not pass the second mediator beside them.

*The exact theorem.* The starting belief is $p=\frac{3}{20}$. A distribution of beliefs is a distribution on $[0,1]$ with the mean $p$. It is a contraction of another one if it arises when beliefs of that one are pooled. Let $M_2$ be the set of distributions that no contraction beats for the second mediator, and $M_1$ the set of those in $M_2$ that no contraction in $M_2$ beats for the first. By Theorem 4.2 of the paper the best payoff of the sender is the largest mean payoff over the distributions in $M_1$ with the mean $p$. There are continuous payoffs $v_1$ and $v_2$ for the two mediators and a bounded, upper semicontinuous payoff $v_S$ for the sender, and there is a distribution $\mu^{\ast}$ in $M_1$ with the mean $p$, such that for all $\mu$ in $M_1$ with the mean $p$

$$
E_\mu[v_S]\le E_{\mu^{\ast}}[v_S],\qquad\text{and}\qquad E_\mu[v_S]\lt E_{\mu^{\ast}}[v_S]\quad\text{if }\mu\text{ has finitely many beliefs.}
$$

*What it does not say.* For many payoffs finitely many signals are enough, as in Example 4.3 of the paper. The payoffs here are built for the purpose. Signals are counted by the different beliefs they lead to, as the authors do in that example. The first sentence of the question, on the least number for each number of mediators, is answered only for two mediators, and only so far that no finite number works for all payoffs.

*Lean.* The file is [Counterexample.lean](Counterexample.lean), and the theorem to read is `counterexample_two_mediators_binary_state`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/arieli-babichenko-sandomirskiy-two-mediators/Counterexample.lean`. Lean starts from the sets $M_1$ and $M_2$. That they describe the game with two mediators is Theorem 4.2 of the paper, which is cited and not proved in Lean.

*Known before.* The model, the description by $M_1$ and $M_2$, the result for one mediator and the question are the work of Arieli, Babichenko and Sandomirskiy. They also show an example in which two mediators make three signals necessary for two states (Example 4.3). Related models in which several informed senders move one after another are due to Li and Norman and to Wu.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, whose newest version is version 2, at the authors' lists on arXiv, at OpenCitations, which lists no work that cites it, at Crossref, which shows no journal version, and at Zenodo. We found no earlier solution. Semantic Scholar and a general web search did not answer. OpenAlex was not asked, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
