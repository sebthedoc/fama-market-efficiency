# The same dealer market can be in a state with trade or in one without

Does a market where customers trade only through dealers have a single steady state?

*Who asked.* Julien Hugonnier, Benjamin Lester and Pierre-Olivier Weill, Frictional Intermediation in Over-the-Counter Markets, Review of Economic Studies 87(3), 2020, 1432 to 1469 ([10.1093/restud/rdz037](https://doi.org/10.1093/restud/rdz037)). They write on page 1444:

"Finally, a natural question is whether the steady-state equilibrium is unique. While we are not able to answer this question in full generality, we provide easily interpretable sufficient conditions in the proposition below."

An asset is traded without an exchange. Customers cannot meet each other. They meet *dealers* by chance, and dealers also meet each other. Everybody holds one unit or none. A customer likes to hold the asset at some times and not at others. A dealer has a fixed liking for it, $x$, which differs from dealer to dealer. When two meet, they trade if the one without the asset values it more, and they share the gain. The value of holding the asset depends on whom one will meet later, and so on who holds it now. In a *steady state* the number of holders of each kind stays the same.

*The answer.* No, not in general. We give one market with two steady-state equilibria. In the first, dealers buy from customers who no longer want the asset and sell to those who want it. In the second, all dealers hold the asset and value it more than any customer does, so they never sell, and customers trade with nobody. The authors count such a state as an equilibrium, and that it exists here follows from their Proposition 3. What we add is an equilibrium with trade for the same numbers. We also give a second market in which both equilibria have trade between dealers and customers. In one of them all dealers take part. In the other, more than nine tenths of the dealers hold the asset and never sell. There the spread of the dealers' liking is chosen so that this second equilibrium exists.

*What it means for prices and markets.* Whether dealers serve customers can depend on what the other dealers do. Suppose that dealers keep the asset for themselves. Then customers hold less of it. A dealer without the asset then finds fewer customers to buy from, and a dealer with it knows that more customers want it. Both make holding more attractive, so no dealer wants to begin selling. If instead dealers trade, the asset is with customers, it can be bought back soon, and selling is worthwhile. So a market of this kind can stand still although nothing is wrong with the asset, the dealers or the customers. The model does not say which of the two states a market will reach.

*An example with invented figures.* The numbers are those of the theorem, for $1000$ customers, $500$ dealers and about $551$ units of the asset. In the state with trade the dealers hold $400$ units and the customers $151$. In a year about $7$ customers sell to a dealer and about $7$ buy from one. A customer who wants the asset values a unit at $9.7$ euros or more, a dealer at $9.3$ to $9.5$, and a customer who does not want it at $5.2$ or less. In the state without trade the dealers hold $500$ units and the customers $51$. A customer who wants the asset values it at $8$ euros, and every dealer at more than $8.6$.

*The exact theorem.* The notation is that of the article. Let $r=\frac{1}{20}$, $\gamma=\frac{1}{10}$, $\rho=\lambda=1$, $\theta=\theta_0=\theta_1=\frac{1}{2}$, $\pi_h=\frac{1}{10}$, $m=\frac{1}{2}$, $s=\frac{146}{265}$, $y_\ell=0$ and $y_h=1$. Let the dealers' liking $x$ be uniform between $\frac{3}{5}$ and $\frac{31}{50}$. Then two steady-state equilibria solve all equations (3.5) to (3.13) of the article. With $W_\ell$ and $W_h$ for the values of the two kinds of customers and $V(x)$ for that of a dealer:

$$
W_\ell\lt V(x)\lt W_h\text{ for all }x,\text{ and dealers hold }\frac{2}{5},
$$

$$
W_\ell\lt W_h\lt V(x)\text{ for all }x,\text{ and dealers hold }\frac{1}{2}.
$$

In the first there is trade between dealers and customers, in the second there is none.

With the same numbers there is also another continuous law of $x$, on an interval inside $\left[\frac{3}{5},\frac{31}{50}\right]$, with two equilibria in which dealers buy from customers and sell to customers all the time. In one, dealers hold $\frac{2}{5}$ of the asset and all of them trade with customers. In the other they hold $\frac{12}{25}$, and the mass $\frac{5091}{10900}$ of the dealers, out of $\frac{1}{2}$, has $V(x)\gt W_h$ and never sells.

*What it does not say.* In the first market one of the two equilibria has no trade with customers. In the second market the law of the dealers is built for the proof, and it is very narrow. For dealers spread evenly, two equilibria with trade were found by computation only. We claim no error in the article. Its Proposition 4 gives two conditions under which the equilibrium is unique, and one of them does not hold here. Nothing is said about which equilibrium is stable, or how common such markets are.

*Lean.* The theorem to read is `not_unique` in [Main.lean](Main.lean). The conditions on the numbers are in `Admissible` and the equations of the article in `IsEquilibrium`, with the full system and not a shortened form of it. The two equilibria are `equilibrium_active` and `equilibrium_dormant`. The second market is the theorem `not_unique_with_trade` in [Active/Main.lean](Active/Main.lean). Its definitions are the same. Lean 4.36.0 with Mathlib accepts both files (26 December 2026). They have no gap (no `sorry`) and no axiom of their own: Lean names only propext, Classical.choice and Quot.sound. To run them, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/hugonnier-lester-weill-2020-uniqueness/Main.lean`, and the same with `Active/Main.lean`.

*Known before.* The model, the equations and Propositions 3 and 4 are from the article. In a second article, Heterogeneity in Decentralized Asset Markets, Theoretical Economics 17(3), 2022, 1313 to 1356 ([10.3982/TE4796](https://doi.org/10.3982/TE4796)), the authors prove that the equilibrium is unique in another model, which has no separate dealers. That markets with search can have several equilibria is known from other models. The survey by Weill, The Search Theory of Over-the-Counter Markets, Annual Review of Economics 12, 2020, lists several reasons.

*How we searched.* On 26 December 2026 we opened four versions of the article from 2018 on, and all have the same sentence. We read the titles of the $61$ citing works that we found and the survey by Weill. A second search was made by an AI session that had no part in the solution, and it also covered Zenodo, DataCite, arXiv and theses. We found no earlier answer. The most important place could not be opened: the authors published a book in 2025 with Princeton University Press, and its Chapter 7 is called Frictional Intermediation ([10.1515/9780691236292-012](https://doi.org/10.1515/9780691236292-012)). We do not know whether it says more on this question. OpenAlex was not read.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
