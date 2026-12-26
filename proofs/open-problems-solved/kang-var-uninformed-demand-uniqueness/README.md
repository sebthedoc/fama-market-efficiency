# With a value-at-risk limit, the demand of the uninformed need not be unique

When is the demand of uninformed investors unique if some informed investors have a value-at-risk limit?

*Who asked.* Hyungjune Kang, Essays in Financial Economics, doctoral thesis, MIT Sloan School of Management, June 2018 ([1721.1/118006](https://hdl.handle.net/1721.1/118006)), Chapter 2, Value-at-Risk Constraint and Price Informativeness, which is based on joint work with Tetsuya Kaji, page 74:

"While we were unable to determine the necessary and sufficient condition on the parameters that results in uniqueness of equilibrium, under reasonable parameters, numerical simulations suggest that in general the solution is unique."

An asset pays an unknown amount. Informed investors have seen a signal about it. Some of them have a value-at-risk limit: the chance of losing more than a set sum may be at most $q$, say one percent. The uninformed see only the price. They know that a price is high either because the news is good or because the supply is small, and they draw their conclusions. How much the price tells depends on how much the uninformed buy themselves. So their total demand $x$ has to solve an equation in which $x$ is on both sides. The thesis shows that a solution always exists and then assumes that there is only one for each price.

*The answer.* It is not always unique: there is an economy with three solutions at one price. At a given price it is unique for every mean supply exactly when one explicit function is increasing. If this holds for some risk tolerance of the uninformed, it holds for every smaller one. A condition written in the parameters themselves, which is what the thesis asks for, is not given.

*What it means for prices and markets.* Where the demand is not unique, the same price fits several amounts bought by the uninformed, and the model does not say which one comes about. The reason lies in the limit. If the informed are seen to hold more, the news is better. But investors who have left their limit behind react less strongly to news than those who are just coming off it. So the price also says less, and the asset looks riskier. If the added risk outweighs the better news, a smaller and a larger purchase can both be right.

*An example with invented figures.* An asset pays $100$ euros on average, with a standard deviation of $4.47$ euros. Five percent of the investors are informed and free, $25$ percent are informed and have a limit with $q$ of one percent, and $70$ percent are uninformed. Apart from the scale in euros, the parameters are those of Figure 2-2 of the thesis. At a price of $132$ euros the equation, with the weights printed in the thesis, has three solutions: the uninformed sell short $6.11$, $5.58$ or $4.99$ papers per head. At prices of $95$, $100$ and $105$ euros we find only one. The price of $132$ euros is $7.2$ standard deviations above the mean, so nobody will see it in such a market. These figures come from a computation and not from a proof.

*The exact theorem.* Let $w_U$ and $\rho_U$ be the mass and the risk tolerance of the uninformed, and $m$ the mean supply. Fix a price $P$. Let $E(d)$ and $V(d)$ be the mean and the variance of the payout for an uninformed investor who expects the informed to hold $d$ in total. Kang's equation is $x=\rho_U\frac{E(d)-P}{V(d)}$ with $d=m-w_Ux$. Let

$$
M(d)=d+w_U\rho_U\frac{E(d)-P}{V(d)}.
$$

- The equation has exactly one solution for every $m$ if and only if $M$ is strictly increasing.
- If it has exactly one solution for every $m$ at one $\rho_U$, then also at every smaller one.
- There are an economy that meets all assumptions of the thesis, a price and a number $\rho_0$ such that for every $\rho_U\ge\rho_0$ there is an $m$ with three different solutions.

*What it does not say.* The condition is about a function that is computed from the parameters, at each price, and not about the parameters themselves. It is for all mean supplies together. For the one mean supply of a given economy it is enough but not necessary. The economy with three solutions in the proof has an extremely small $q$. So it does not contradict the words "under reasonable parameters", and we have no proof of several solutions at usual parameters. We say nothing about which solution is chosen.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `unique_iff`, `unique_of_le` and `three_solutions`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/kang-var-uninformed-demand-uniqueness/Main.lean`. The economy, the demand under the limit in its seven pieces and the means and variances of the uninformed are defined in the file. The thesis prints the weights of the seven pieces without a factor that Bayes' rule for the price would add. The theorems hold for both versions.

*Known before.* The model, the demand under the limit, the equation and the existence of a solution are the work of Kang and Kaji. That limits on informed investors can lead to several equilibria is known from other models: Yuan (2005) shows it for borrowing limits. Pálvölgyi and Venter (2015) and Breon-Drish (2015) study uniqueness in markets of this kind without a limit. That a continuous function takes every value once exactly when it is strictly monotone is standard. New are the function $M$ for this model and the economy with three solutions.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. The quoted page was read twice from an image of the page. They looked at the home page of Tetsuya Kaji, at a paper by Kaji and Kang of 2025, which is about another question, at Crossref and at Zenodo. We found no earlier solution and no later version of the chapter. The list of references of the chapter was not read, Semantic Scholar refused, and OpenAlex was not asked. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
