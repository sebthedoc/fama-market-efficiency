# A good harvest can lower the price even if a bad one tends to follow

If good harvests tend to be followed by bad ones, does a good harvest raise the price at a given amount on hand?

*Who asked.* Angus Deaton and Guy Laroque, Competitive Storage and Commodity Price Dynamics, Journal of Political Economy 104(5), 1996, 896 to 923 ([10.1086/262046](https://doi.org/10.1086/262046)). They write on page 903:

"We suspect that in the special case in which the harvest follows the linear autoregression (4) with i.i.d. innovations and with $\rho \lt 0$, good harvests will increase the current price conditional on current availability; however, we have made no progress in proving this conjecture, even under relatively restrictive conditions."

A crop is harvested once a year. Part of it is eaten, and the rest can be stored until the next year. Of each stored unit the share $\delta$ spoils. Those who store do not mind risk, pay the interest rate $r$, and store as long as the expected price covers their costs. The price $f(x,z)$ depends on two things: the amount on hand $x$, which is the harvest and what is left of the old stock, and the harvest $z$ itself. The harvest matters beyond the amount on hand because it tells something about the coming harvests. The number $\rho$ says how. If $\rho$ is negative, a good harvest tends to be followed by a bad one.

*The answer.* No, not as stated. The conjecture has no condition on how much spoils. When $\rho\lt-(1-\delta)$, a good harvest can lower the price at the same amount on hand. We prove this for one set of numbers, with $\delta=\frac{1}{2}$ and $\rho=-\frac{9}{10}$. Three limits belong to this answer. It needs enough spoilage: if nothing spoils, $\delta=0$, no $\rho$ between $-1$ and $0$ meets the condition, and that case stays open. The two states of our example do not come up in the long run. And we have not read the companion article by Chambers and Bailey (1996), where a remark on this question would be most likely.

*What it means for prices and markets.* A good harvest carries two pieces of news. Next year's harvest will probably be smaller, and the one after that larger again. If stock is held for two years, the price today depends on how much there will be in the second year. The smaller harvest of next year is felt then only through what is stored from it, and a part of that spoils. The larger harvest of the second year is felt in full. When much spoils, the second piece of news weighs more, and the price falls. So the sign of the news in a harvest depends on how well the good keeps, and not only on the pattern of the harvests.

*An example with invented figures.* The numbers are those of the theorem. The price in euros is $260$ minus the tonnes eaten. The average harvest is $110$ tonnes, half of the stock spoils each year, and the interest rate is $5$ percent. There are $220$ tonnes on hand. In one case $10$ of them are this year's harvest, in the other $20$. After the harvest of $10$ one expects $200$ tonnes next year and $29$ the year after. After the harvest of $20$ one expects $191$ and $37.1$. Half of next year's harvest and the whole of the following one make $129$ tonnes in the first case and $132.6$ in the second. The better harvest promises more for the second year, and the price today is lower: $46.83$ euros instead of $47.46$.

*The exact theorem.* The inverse demand is $P(q)=260-q$. The next harvest is $110-\frac{9}{10}(z-110)+10$ or $110-\frac{9}{10}(z-110)-10$, each with the chance $\frac{1}{2}$, so all harvests stay between $10$ and $210$. Let $\delta=\frac{1}{2}$ and $r=\frac{1}{20}$. Let $f$ be a function on the states with $10\le z\le210$ and $z\le x$ that solves equation (8) of the article,

$$
f(x,z)=\max\left\lbrace\frac{1-\delta}{1+r}E\left[f\left(z'+(1-\delta)I,z'\right)\right],P(x)\right\rbrace,\qquad I=x-P^{-1}(f(x,z)),
$$

where $z'$ is the next harvest and $I$ the stock. Suppose that $f$ is bounded above and never rises in $x$. Then

$$
f(220,10)=\frac{27100}{571},\qquad f(220,20)=\frac{26740}{571}\lt f(220,10).
$$

*What it does not say.* The two states are not reached in the long run. With these numbers, after many years there are at most about $79$ tonnes on hand when the harvest is $10$, and at most about $89$ when it is $20$. The conjecture is about the price function, which is defined at all states, and there it fails. Whether it can also fail at states that come up again and again is not proved here. With the numbers of the theorem a numerical search found no such case. With another demand curve, much steeper when little is on hand, a numerical solution did find the price falling at a few states that a simulated long run visits. Neither is a proof. The case $\delta=0$ stays open too. The theorem is for one set of numbers. That the sign turns at $\rho=-(1-\delta)$ when stock is held for exactly two years and demand is a straight line is shown on paper in PROOF.md.

*Lean.* The theorem to read is `deaton_laroque_counterexample` in [Main.lean](Main.lean), and equation (8) is `SatisfiesEq8`. The theorem speaks of every function $f$ with the stated properties. That there is one is not proved in Lean. The article states it on pages 901 and 902 for prices that cannot be negative, and PROOF.md shows why that function also solves the equation used here. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/deaton-laroque-1996-negative-ar1-monotonicity/Main.lean`.

*Known before.* The model and equation (8) are from the article. It also names the two pieces of news: "while more today means less next year, there will be more again the year after, and so on". For harvests where a good one makes the next one better, it cites Chambers and Bailey (1994; 1996, Theorem 3): the price falls with the harvest. Gouel, Ma and Stachurski (Journal of Economic Theory, 2024, [arXiv:2308.07577](https://arxiv.org/abs/2308.07577)) prove a result of the same direction in Proposition 3.1 for such harvests. Negative $\rho$ is outside it.

*How we searched.* On 26 December 2026 we filtered the $609$ citing works that Semantic Scholar lists by words in the title and read about $110$ titles. A second search was made by an AI session that had no part in the solution. It also covered Zenodo, arXiv, Crossref and HAL. We found no earlier answer. Two likely places were not opened: Chambers and Bailey, A Theory of Commodity Price Fluctuations, Journal of Political Economy 104(5), 1996, the companion article in the same issue, and Williams and Wright, Storage and Commodity Markets, 1991, Chapter 8. Google Scholar was not searched.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
