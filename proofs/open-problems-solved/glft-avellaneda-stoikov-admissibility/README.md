# A market maker without inventory limits: the quotes have no lower bound

Are the prices of the well-known market maker model allowed when the inventory has no limit?

*Who asked.* Olivier Guéant, Charles-Albert Lehalle and Joaquin Fernandez-Tapia, Dealing with the Inventory Risk: A Solution to the Market Making Problem, [arXiv 1105.3115](https://arxiv.org/abs/1105.3115), version 5, published in Mathematics and Financial Economics 7(4), 2013, 477 to 507 ([10.1007/s11579-012-0087-0](https://doi.org/10.1007/s11579-012-0087-0)). Page 3 of version 5 says:

"(the admissibility of the quotes obtained in the original Avellaneda-Stoikov model appears in fact to be an open problem!)"

Page 23 says that "in the absence of inventory limits, no proof of optimality is available for the quotes claimed to be optimal" in the original article "and their admissibility appears to be an open problem."

The original article is by Marco Avellaneda and Sasha Stoikov, High-frequency trading in a limit order book, Quantitative Finance 8(3), 2008, 217 to 224.

A market maker offers all the time to buy one unit at a price somewhat below the middle price and to sell one unit at a price somewhat above it. The two distances from the middle price are the *quotes*. The smaller a distance is, the more often somebody trades at that price. The middle price moves at random, so an inventory is a risk, and the market maker does not like risk. Avellaneda and Stoikov (2008) found equations for the best quotes. They put no limit on how many units the market maker may hold or owe. Page 5 of the later paper says which quotes are *admissible*: those that are bounded from below. So there must be one level below which neither distance ever goes, whatever happens. With a limit on the inventory the authors prove that the exact quotes are admissible and the best ones.

*The answer.* Without a limit on the inventory the exact quotes are not admissible in the class of the paper. This holds for any values of the parameters. For every level there is an inventory at which one of the two quotes is below that level for some time, and the market maker comes to such an inventory with a positive chance, whatever the inventory was at the start.

*What it means for prices and markets.* A market maker with a very large inventory wants above all to get rid of it. So the price at which this market maker sells falls below the middle price, and the larger the inventory, the further it can fall. A negative distance means just this: selling for less than the middle price, or buying for more. Without a limit on the inventory there is no largest discount. The proof that the quotes are the best ones needs such a largest discount, because it keeps the rate of trades bounded. So the inventory limits in the later paper do real work in the proof. A trading desk has limits in any case, and with limits the theorem of the paper holds.

*An example with invented figures.* A market maker trades in lots, with one hour left. In one hour the middle price typically moves $10$ cents. At a distance of zero there would be $20$ trades per hour on each side, and each cent of distance lowers this number by about $39$ percent. The dislike of risk is $0.01$ per cent of money. With no inventory both quotes are $2.17$ cents. With $10$ lots in hand the exact quote for selling is $-1.25$ cents, so the market maker sells for $1.25$ cents less than the middle price. With $20$ lots it is $-3.48$ cents and with $40$ lots $-6.09$ cents. The theorem says that this goes on below any level.

*The exact theorem.* Let the middle price have the drift $\mu$ and the volatility $\sigma\gt0$, let trades at the distance $\delta$ arrive at the rate $Ae^{-k\delta}$ with $A,k\gt0$, let $\gamma\gt0$ be the risk aversion and $T\gt0$ the end. Put $\alpha=\frac{k}{2}\gamma\sigma^2$ and $\eta=A(1+\frac{\gamma}{k})^{-(1+\frac{k}{\gamma})}$. For all whole numbers $q$ let

$$
v_q'(t)=(\alpha q^2-k\mu q)v_q(t)-\eta(v_{q-1}(t)+v_{q+1}(t)),\qquad v_q(T)=1,\qquad v_q\gt0.
$$

The exact quotes for buying and for selling with the inventory $q$ are

$$
\delta^b(t,q)=\frac{1}{k}\ln\frac{v_q(t)}{v_{q+1}(t)}+\frac{1}{\gamma}\ln(1+\frac{\gamma}{k}),\qquad
\delta^a(t,q)=\frac{1}{k}\ln\frac{v_q(t)}{v_{q-1}(t)}+\frac{1}{\gamma}\ln(1+\frac{\gamma}{k}).
$$

- These equations have exactly one bounded solution. The result below holds for every positive solution, bounded or not.
- For every $t_0$ with $0\le t_0\lt T$ there is no number $M$ with $\delta^b(t,q)\ge M$ and $\delta^a(t,q)\ge M$ for all $t$ from $t_0$ to $T$ and all $q$.
- For every inventory $q_0$ at the start and every $M$ there are an inventory $q$ and times $t_1\lt t_2$ such that, with a positive chance, the inventory is $q$ from $t_1$ to $t_2$ and one of the two quotes is below $M$ all that time.

*What it does not say.* The result is about admissibility in the class of the paper and about nothing more. Whether these quotes are the best ones in a wider class, which does not ask for a lower bound, stays open. It also stays open whether the best result within the class of the paper equals the value that the equations give. We read "bounded from below" as one bound for all that can happen, as the authors use it in their own proof (footnote 13 and pages 29 to 30). If each path of the inventory could have its own bound, the question would be another one, and our proof does not answer it. The result is about the exact quotes. The approximate formulas in the two articles are linear in the inventory, so they are not bounded from below either. This was visible in print before.

*Lean.* The theorems to read are `avellaneda_stoikov_unbounded_nonadmissibility` and `exists_positive_measure_quote_process_below` in [Main.lean](Main.lean). Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/glft-avellaneda-stoikov-admissibility/Main.lean`. The file also proves that these quotes maximize the expression in the equation for the best quotes. The chance of a path of the inventory is defined in the file by its density, the usual formula for trades that arrive at given rates.

*Known before.* The model and the equations are from Avellaneda and Stoikov (2008). The change of variables that makes the equations linear, the class of admissible quotes and the theorem with inventory limits are from Guéant, Lehalle and Fernandez-Tapia. An earlier text of theirs (HAL hal-00628528, September 2011) already treats the problem without limits: it states that the linear equations have a unique positive solution, in a class of its own, and gives the quotes. Version 5 also refers to an unpublished proof by Guéant and Lehalle that the equations of the original model have exactly one solution. What we add is the answer on admissibility.

*How we searched.* On 26 December 2026 we went through the titles of the $647$ works that Semantic Scholar lists as citing the two articles, searched arXiv and Crossref and opened the works nearest to the question. A second search was made by an AI session that had no part in the solution. We found no earlier answer. Every theorem of this kind that we found puts a bound on the inventory. Some gaps remain: the journal version of the article was not read, and neither were the book by Guéant (2016), the book by Cartea, Jaimungal and Penalva (2015) and the unpublished proof. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
