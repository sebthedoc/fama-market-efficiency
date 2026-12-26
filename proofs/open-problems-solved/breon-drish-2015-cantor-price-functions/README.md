# A continuous price shows one linear mix, when beliefs are given at every price

Must a continuous price depend on value and supply through one linear mix, even if it moves like a Cantor function?

*Who asked.* Bradyn Breon-Drish, On Existence and Uniqueness of Equilibrium in a Class of Noisy Rational Expectations Models, Review of Economic Studies 82(3), 2015, 868 to 921 ([10.1093/restud/rdv012](https://doi.org/10.1093/restud/rdv012)). Proposition 2.2 of the Online Appendix (23 January 2015, page 12) asks that the derivative of the price in the supply is not zero for almost every supply. Footnote 5 says about this condition:

"It rules out price functions that are singularly continuous in the $z$ variable (Cantor-like functions). As such price functions seem economically implausible and because giving the matter a full treatment would substantially complicate the proof I do not pursue it here. I conjecture that the Proposition remains true without this restriction."

An asset has an unknown value $v$, and its supply $z$ is random. Very many traders each have a private signal: the value plus an error of their own. They also see the price $P(v,z)$ and learn from it. The price is of the *generalized linear form* if it depends on $v$ and $z$ only through one mix $av-z$. Proposition 2.2 says that every continuous equilibrium price is of this form. A *Cantor-like* function is continuous and rises, but its derivative is zero almost everywhere. The question is whether such a price could be an equilibrium of another form.

*The answer.* In part. We drop the condition on the derivative, but we use a definition of equilibrium of our own that asks for more: at every possible price there is a belief about the value, this belief never puts all its weight on the price itself, demand is best for every signal, and the market clears in every state. Then every continuous price is of the generalized linear form. The printed conjecture itself stays open.

*What it means for prices and markets.* The result is about how much a price can tell. If two states have the same mix of value and supply, a good asset in large supply and a worse one in small supply, the price must be the same in both, and nobody can tell them apart from the price. This limits what a market can reveal, even to those who know the whole model. The theorem says that a price with a very rough shape does not escape this limit, as long as traders have a sensible belief at each price.

*An example with invented figures.* A share is worth $10$ euros on average, with a standard deviation of $1$. The supply is $5$ on average, with a standard deviation of $2$. The errors of the private signals have the variance $\frac{1}{2}$, and the traders have the risk tolerance $1$. The mix is then $2v-z$. The linear equilibrium of this market has the price $\frac{1}{4}\left((2v-z)+10+\frac{1}{2}(2v-z+5)\right)$. If the share is worth $10$ euros and the supply is $4$, the price is $9.125$ euros. If the share is worth $11$ euros and the supply is $6$, the mix is $16$ again, and the price is $9.125$ euros again. The theorem says that every continuous equilibrium price of this market, with beliefs given at every price, has to be the same in these two states.

*The exact theorem.* Let $V$ and $Z$ be intervals, and let $P$ be continuous on the pairs $(v,z)$ with $v$ in $V$ and $z$ in $Z$. All traders have constant absolute risk aversion with the risk tolerance $\tau\gt0$, and the errors of their signals are normal with the variance $\sigma^2\gt0$. Suppose:

- For every price $p$ that $P$ takes there is a probability law $\kappa_p$ on the real line, the belief about the value given the price, and $\kappa_p$ is not the law with all its weight at $p$.
- For each such $p$ and every signal $s$ the demand $X(s,p)$ is best for a trader who combines $\kappa_p$ with the signal.
- In every state $(v,z)$ the market clears.

Then for all $v,v'$ in $V$ and $z,z'$ in $Z$

$$
av-z=av'-z'\quad\text{implies}\quad P(v,z)=P(v',z'),\qquad a=\frac{\tau}{\sigma^2}.
$$

Nothing is assumed about the derivative of $P$ or about a density.

*What it does not say.* Beliefs are defined here at each single price. The rule of Bayes, which should tie the belief $\kappa_p$ to the law of the value given the price, is not needed for the conclusion, so the theorem does not ask for it. It holds for the true conditional law too, when that law is given at every price and meets the conditions. But the rule of Bayes fixes a belief only for almost every price, and the paper does not say what happens at the others. If beliefs are left free there, we cannot rule out a continuous price that shows the mix $av-z$ and in addition something more about the value. So the conjecture is not settled. In Lean all traders have the same $\tau$ and the same $\sigma$. PROOF.md explains on paper why different ones change only the number $a$.

*Lean.* The theorem to read is `prop_2_2_of_pointwise_equilibrium` in [Main_v2.lean](Main_v2.lean), and the definition is `PointwiseEquilibrium`. Market clearing is written there as $X(v,P(v,z))=z$. This is the total demand, because demand is linear in the signal and the errors have the mean zero, and that step is on paper. Lean has no example of such an equilibrium. The linear equilibrium of the article is one. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/breon-drish-2015-cantor-price-functions/Main_v2.lean`.

*Known before.* The model, Proposition 2.2 and the plan of the proof are from the article and its appendix: demand is linear in the signal, so the clearing of the market shows the mix, and continuity does the rest. Pálvölgyi and Venter (draft of November 2015) build equilibria with prices that are not continuous, and write that they have no uniqueness result for continuous prices in the model with very many traders.

*How we searched.* On 26 December 2026 we read the titles of the $74$ citing works that Semantic Scholar lists. A second search was made by an AI session that had no part in the solution. We found no earlier answer. Not opened were the printed article (we read the Online Appendix and a draft of 2014) and a newer draft by Pálvölgyi, Venter and Yang, Multiple Equilibria in Noisy Rational Expectations Economies. Zenodo and OpenAlex gave no answer.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
