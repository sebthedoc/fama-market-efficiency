# Large traders who choose how strongly to react to the price have exactly one equilibrium

Do a few large traders who choose how strongly to react to the price always have exactly one equilibrium?

*Who asked.* Michail Anthropelos, Constantinos Kardaras and Georgios Vichos, Effective Risk Aversion in Thin Risk-Sharing Markets, Mathematical Finance 30(4), 2020, 1565 to 1590 ([10.1111/mafi.12258](https://doi.org/10.1111/mafi.12258)). Their Theorem 3.4 says that there is exactly one Nash equilibrium if at most one trader has a *beta* above one. Footnote 3, on page 16 of the version [arXiv:1707.05096v2](https://arxiv.org/abs/1707.05096v2), adds:

"We conjecture that Theorem 3.4 is true in all cases, although we do not have a rigorous proof of this claim."

A few traders hold risky positions and meet once to share the risk. Each submits a demand: how much to buy or sell at each price. How strongly it reacts to the price is its *elasticity*. An honest trader would submit an elasticity equal to the own *risk tolerance*, a number that says how much risk the trader is willing to bear. But with few traders each one moves the price, so another elasticity can pay better. In the game each trader chooses the elasticity, from zero to infinity. A trader's *beta* says what share of the market risk the trader carries before the trade. The betas add up to one, and a beta can be negative.

*The answer.* Yes, the conjecture is true. With at least two traders and any betas there is exactly one Nash equilibrium. The condition on the betas is not needed. Two things belong to the statement, as in the paper. The total exposure of all traders to the securities is not zero. And if the demand of the others is infinitely elastic, a trader answers with the elasticity that the paper prescribes in its equation (2.6).

The second point matters. When the others react infinitely strongly, the price does not move, and every finite elasticity gives a trader the same payoff. The payoff then does not say which one to choose. The paper takes the limit of the best answers. If one asks only for the inequality in its Definition 3.1, that no trader can gain by another choice, there can be several equilibria, with different prices. This happens also in cases that Theorem 3.4 covers, so that theorem needs (2.6) too.

*What it means for prices and markets.* In markets with few participants, such as trades between large banks, the price depends on how each one acts on the others. If such a game had several equilibria, the same risks and the same traders could give different prices, and the model could not say which. Here the price is settled by the data. So one can compute how far it lies from the price that honest demands would give. The authors proved this for markets in which at most one trader carries more than the whole market risk. It also holds when several do, for example when two funds hold large positions and a third trader has sold short.

*An example with invented figures.* A security is expected to pay $100$ euros, with a standard deviation of $10$ euros. Three traders each have a risk tolerance of $10000$ euros. The first holds $3000$ units, the second $2000$, and the third is short $4000$. Their betas are $3$, $2$ and $-4$, so two of them are above one and Theorem 3.4 does not apply. If all submit honest demands, the price is $96.67$ euros and each ends with about $333$ units. In the one equilibrium of the game the first trader reacts to the price $10$ times as strongly as an honest one, the second about $3.3$ times, and the third not at all: it buys back its $4000$ units at any price. The price is $99.25$ euros. The first sells $2250$ units and keeps $750$, the second sells $1750$ and keeps $250$.

*The exact theorem.* There are finitely many traders $i$, at least two, with risk tolerances $\delta_i\gt0$, and finitely many securities with a covariance matrix $C$ of full rank. Payoffs and positions are normal, and each trader has constant absolute risk aversion $\frac{1}{\delta_i}$. Let $a_i$ be the exposure of trader $i$ to the securities, and $a_I=\sum_ia_i\ne0$. The betas are

$$
\beta_i=\frac{\langle a_I,Ca_i\rangle}{\langle a_I,Ca_I\rangle},\qquad\sum_i\beta_i=1.
$$

If the traders submit $\theta_i\in[0,\infty]$ with the sum $\theta_I\gt0$, the price (measured from the expected payoff) and the trades are

$$
p=-\frac{1}{\theta_I}Ca_I,\qquad q_i=\frac{\theta_i}{\theta_I}a_I-a_i,
$$

where $\frac{\theta_i}{\theta_I}=1$ if $\theta_i=\infty$. A Nash equilibrium is a vector in which each $\theta_i$ is the best response to the sum $\theta_{-i}$ of the others. For $\theta_{-i}\lt\infty$ this is the choice with the highest utility. For $\theta_{-i}=\infty$ it is, by (2.6),

$$
\theta_i=\delta_i\max(0,1+\beta_i).
$$

Then there is exactly one Nash equilibrium. It also satisfies the inequality of Definition 3.1 as printed, for every trader and every other choice in $[0,\infty]$.

*What it does not say.* The theorem is about this game, in which a trader chooses only the elasticity and not the whole demand. Demands are linear, payoffs are normal, and all know the betas. If the total exposure is zero, every vector is an equilibrium, as the paper notes, and all give the same price and trades. Without (2.6) the theorem is false. An example has one security, two traders with risk tolerance $1$ and the betas $\frac{6}{5}$ and $-\frac{1}{5}$. Both $\left(\infty,\frac{1}{5}\right)$ and $\left(\frac{10}{3},\frac{10}{17}\right)$ satisfy the inequality, with the prices $0$ and $-\frac{51}{200}$. We claim no error in the article, which uses (2.6). One point is our own reading: if all elasticities are zero, no price clears the market, and we take it that nobody trades. This occurs only as a deviation.

*Lean.* The theorem to read is `AKV.conjecture` in [AKV/Main.lean](AKV/Main.lean). The market, the payoff, the best response and the equilibrium are defined in [AKV/Statement.lean](AKV/Statement.lean). The best response to an infinite elasticity is there by definition, and all others are proved from the payoff. `AKV.ex_unique` shows that $\left(10,\frac{10}{3},0\right)$ is the only equilibrium for the betas $3$, $2$ and $-4$. In [AKV/Reader.lean](AKV/Reader.lean), `nash_ineq` says that the inequality of Definition 3.1 holds, and `ineq_not_unique` that this inequality alone does not give uniqueness. The payoff is the certainty equivalent as the paper computes it on page 8. That it follows from normal laws is not in Lean. Lean 4.36.0 with Mathlib accepts all seven files (26 December 2026). They have no gap (no `sorry`) and no axiom of their own: Lean names only propext, Classical.choice and Quot.sound. To run them, in the folder `proofs/lean`: `lake exe cache get`, then `bash ../open-problems-solved/anthropelos-kardaras-vichos-nash-elasticity/build.sh .`, which checks the files in the right order.

*Known before.* The model, the best responses, Theorem 3.4 and the case in which one trader takes all the risk (Proposition 3.6) are from the article. When no beta is above one, that there is at most one equilibrium also follows from a known way of treating such games, in which each trader's share falls as the total elasticity grows. With a beta above one a share can have two values, and that argument stops. Anthropelos and Kardaras have a uniqueness theorem for a related model of price impact ([arXiv:1802.09954](https://arxiv.org/abs/1802.09954)). It does not contain this conjecture.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. The conjecture stands unchanged in the arXiv version, in the accepted version at the London School of Economics, in the thesis of Vichos (2019) and in the copy on the first author's page. We looked at the four works that Semantic Scholar lists as citing the article, at older models of the same kind and at the web. We found no earlier proof, and no older theorem that gives it. The journal's own PDF could not be opened, so we do not know whether the printed article keeps the footnote. Two of the citing works were read only as abstracts: the survey by Rostek and Yoon in the Journal of Economic Literature (2025) and Curatola (2022). OpenAlex and Google Scholar were not read.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
