# No cost of trading always stops sellers from buying back

Does a high enough cost of trading stop sellers from buying back?

*Who asked.* Akash Deep and Svetlozar T. Rachev, The critical transaction cost in market impact games: a proof for convex decay kernels, and counterexamples, [arXiv 2612.01403](https://arxiv.org/abs/2612.01403), version 1 of 1 December 2026, page 20:

"Question 4.3. Let n = 2 and γ = 0. Let $G:[0,\infty)\to[0,\infty)$ be nonincreasing and nonconstant, with $t\mapsto G(|t|)$ strictly positive definite and with right derivative $G^{\prime}(0+)=0$. Is it true that for every θ ≥ 0 there is a time grid on which v has a negative component?"

*The answer.* Yes, and for every number of traders from two on.

*What it means for prices and markets.* Several large traders must each sell the same amount of a stock by the same date. Each sale pushes the price down, and the push then fades. In such games it can pay a seller to buy back for a while, only because the others are there. Then the same shares go back and forth between the sellers. A cost on each trade is meant to stop this. For a push that fades fast at first and slowly later, the authors prove that a certain cost is enough on every calendar of trading dates, if all have the same amount to sell. We show the other side: if the push hardly fades in the first moment, no cost is enough for all calendars. However high it is, there are dates at which a seller buys back. So the way the push fades in the first moments can by itself decide that no tax on trades rules this out. The dates in the proof are chosen for each cost, with many of them very close together. Nothing is claimed about one fixed calendar, about dates at equal distances (the numbers in Table 3 of the paper are for those), or about real markets, and the amounts bought back can be very small.

*An example with invented figures.* Two traders sell equal amounts, and the push of a trade fades as $G(u)=1/(1+u^2)$. If the push faded in a convex way from the same height, a cost of $\theta=1/4$ would be enough. Take four times that, $\theta=1$, and $19$ dates: $17$ very close together, one a hundredth of a unit of time later and one a unit of time after the $17$. On the last date but one each trader buys back about $0.04$ percent of what they must sell. With $\theta=1/4$ and five dates it is $0.43$ percent.

*The exact theorem.* The trading dates are $t_0\lt t_1\lt\cdots\lt t_N$ with $t_0\ge 0$. A trade of one unit pushes the price by $G(u)$ after the time $u$, and $\theta\ge 0$ is the cost of trading, which grows with the square of the trade. There are $n$ traders without fear of risk who each hold the same amount and must sell it all. In the equilibrium of Luo and Schied (2019) each of them trades a multiple of one vector $v$, whose parts, one for each date, add up to $1$. It is a positive multiple of the solution $x$ of $Ax=1$ (every row gives $1$), where $A$ has the entries

$$
A_{ii}=\frac{n+1}{2}G(0)+2\theta,\qquad A_{ij}=G(t_j-t_i)\quad(i\lt j),\qquad A_{ij}=n\thinspace G(t_i-t_j)\quad(i\gt j)
$$

A part of $v$ below zero means that sellers buy at that date. Let $G$ be nowhere below zero, never rising and not constant for $u\ge 0$, let $G(|t|)$ be strictly positive definite, and let its slope at $0$ from the right be $0$. Then for every $n\ge 2$ and every $\theta\ge 0$ there are dates $t_0\lt\cdots\lt t_N$ for which $v$ has a part below zero.

(Strictly positive definite means that $\sum_{i,j}c_ic_jG(|s_i-s_j|)\gt 0$ for all different times $s_i$ and all numbers $c_i$ that are not all zero.)

*Why.* Suppose that nobody ever buys back. Put many dates very close together. The trades there then fall quickly from date to date, so that the last one is as small as we like. Add one date shortly after and one much later. Because the push hardly fades at first, the date shortly after gives almost no reason to trade. Comparing it with the date before it then forces the trade at the late date to be close to nothing. But the late date must carry a trade of some size. This is a contradiction.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `flat_kernel_negative_trade`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/flat-impact/Main.lean`. Lean checks the whole theorem for the vector $v$ given by the matrix above. That $v$ describes the equilibrium is taken from Luo and Schied and from the paper, and is not in the Lean file. The figures of the example were computed with 60 digits and are not in the Lean file.

*Known before.* The question, the vector and numerical signs of the answer (Table 3) are the work of Deep and Rachev. The game is that of Schied and Zhang (2019) and Luo and Schied (2019). For convex $G$, Deep and Rachev, Wu and Peng, and Coad (all December 2026) prove that the cost $(n-1)G(0)/4$ is enough on every grid. For $1/(1+u^2)$ and other kernels that are not convex, cases with buying back at the cost $1/4$ are known from Deep and Rachev, from Wu and Peng and from Coad. For one trader without a cost of trading, Alfonsi, Schied and Slynko (2012) showed that a lack of convexity near zero leads to trades of both signs, as Deep and Rachev report.

*How we searched.* Two searches were made on 26 December 2026. They read version 1 of the paper, the only one, and the code of its authors, the papers of Wu and Peng and of Coad on Zenodo in full, and a public list of open problems that also names this question, and searched the web by title, authors and topic. We found no earlier solution. Not everything was open to us: SSRN did not let us in, the search of arXiv, Semantic Scholar and OpenAlex gave no answers on that day, older papers were seen by their summaries only, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
