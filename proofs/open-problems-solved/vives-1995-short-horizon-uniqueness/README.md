# One market with short-term traders, three equilibria

When informed traders hold for one period only, is there always just one linear equilibrium?

*Who asked.* Xavier Vives, Short-Term Investment and the Informational Efficiency of the Market, Review of Financial Studies 8(1), 1995, 125 to 160, Remark 3.2, pages 139 to 140:

"The uniqueness of the linear equilibrium is not asserted (no attempt is made to prove it since none of the results hinge on the uniqueness issue). For the $N=2$ case uniqueness is easily established (at least for the case $\tau_{\varepsilon t}=0$ for $t=2,\ldots,N$) and simulations also support the uniqueness conjecture for larger $N$."

His book Information and Learning in Markets (Princeton, 2008), chapter 8, repeats it: "simulations also support the uniqueness conjecture for larger $T$". We quote the book from the author's copy of December 2009.

An asset is traded in $N$ periods and then pays its value $v$. Many small informed traders each have a signal about the value, with an error of their own. They dislike risk, and they hold for one period only: a trader who buys in period $n$ sells at the price of period $n+1$, and only the last ones wait for $v$. Others trade for reasons that have nothing to do with the value, which is called noise trading. Market makers who are risk neutral and compete see the orders and set each price equal to the best forecast of $v$. In a *linear equilibrium* an informed trader with signal $s$ holds $a_n(s-p_n)$ in period $n$ when all signals come at the start. The number $a_n$ says how strongly the trader acts on the signal. The condition $\tau_{\varepsilon t}=0$ for $t\ge2$ in the quote means just this: no private information comes after the first period.

*The answer.* No, not for every $N$ above two. We give a counterexample to the conjecture: a market with $N=4$, and all private information at the start, that has three linear equilibria. Whether $N=3$ can have more than one is not settled.

*What it means for prices and markets.* A trader who sells at the next price earns on the signal only if the next price moves towards the value. So traders trade more when the next price will be more precise, and that price is more precise when the traders act strongly on their signals early on. With little public knowledge at the start this feeds on itself. If everybody expects prices that tell little for a while, traders hold back and the prices do tell little. If everybody expects precise prices, traders act at once and the prices are precise. The value, the signals and the noise have the same distributions in both cases. How much a price knows is then not settled by what the traders know. It also depends on what they expect of the next price. No one here is irrational, and every price is the best forecast from the orders.

*An example with invented figures.* A share pays a value that has a standard deviation of $14.1$ euros around what the public expects. Each informed trader's signal has an error with a standard deviation of $1$ euro. The noise trading of a period has a standard deviation of half a share per informed trader, and the traders' risk aversion is $1$ per euro. There are four periods. The table shows the three equilibria. The first four columns are the shares that a trader holds for each euro by which the signal lies above the price. The last two are the standard deviation of the gap between price and value.

| | $a_1$ | $a_2$ | $a_3$ | $a_4$ | gap at the first price | gap at the last price |
|---|---|---|---|---|---|---|
| Cautious | $0.160$ | $0.305$ | $0.553$ | $1$ | $3.04$ euros | $0.90$ euros |
| Middle | $0.456$ | $0.475$ | $0.605$ | $1$ | $1.09$ euros | $0.81$ euros |
| Bold | $0.534$ | $0.541$ | $0.632$ | $1$ | $0.93$ euros | $0.76$ euros |

In the cautious equilibrium the first price is more than three times as far from the value as in the bold one. The last prices differ less, but they still differ.

*The exact theorem.* Let the value $v$, the signal error and the noise trades $u_1,\ldots,u_4$ be independent and normal with mean zero and variances $200$, $1$ and $\frac{1}{4}$ (each $u_t$). Let the risk aversion be $1$ (constant absolute risk aversion), let all signals come before period $1$, and let there be four trading periods. Then there are three linear equilibria in which every price moves, and their numbers $a_3$ are different. In the notation of the paper, with $\tau_n=\tau_v+\tau_u\sum_{t\le n}(a_t-a_{t-1})^2$ and $a_0=0$, the system of Proposition 3.1 is here

$$
a_n=\frac{1}{1+\frac{1}{\tau_{n+1}}}\quad(n=1,2,3),\qquad a_4=1,\qquad \tau_v=\frac{1}{200},\quad\tau_u=4,
$$

and it has three solutions, each of which is an equilibrium of the market itself.

*What it does not say.* Equilibria in which some price does not move are excluded, as in the article's Proposition 3.1, where one divides by the variance of the price change. They exist, even for $N=2$: if every generation of traders takes over the same position, prices stand still after period $1$, and all but the last generation are indifferent. So "unique" in the article and "three" here are about equilibria in which every price moves. The theorem does not say that there are several equilibria for every $N$ above two, or for most markets. At many parameters we found just one. We show three equilibria in our market and do not show that there are no more. For $N=3$ with all signals at the start we looked at $9{,}000$ parameter points and found no second equilibrium, which is not a proof. Vives's own results are not touched: they do not rest on uniqueness, as he says himself. The theorem is also no objection to his simulations. He took $v$ with variance $1$ and, in footnote 14 on page 142, gives the range of the other parameters: risk aversion from $1$ to $4$, noise variance from $0.05$ to $2$, error variance from $0.1$ to $2$ and up to $25$ periods. Our example, brought to the same scale, has risk aversion $14.14$ and error variance $0.005$ and lies outside. Several equilibria also occur inside his range, for example with five periods, risk aversion $2$, error variance $0.11$ and noise variance $0.64$. That was shown with exact fractions on a computer and not in Lean. The region is small, so a careful simulation can miss it.

*Lean.* The theorem to read is `not_unique` in [Main.lean](Main.lean). Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/vives-1995-short-horizon-uniqueness/Main.lean`. The file writes normal variables as vectors, with covariance as the inner product. It also proves that such markets exist (`market_exists`) and that the position in the definition is the best one for a normal return (`cara_demand`). That the next price is normal given what a trader knows is the standard fact about normal variables. It is used in reading the definition and is not proved in the file.

*Known before.* The model, the system of equations and uniqueness for $N=2$, at least when all signals come at the start, are from Vives (1995). Several equilibria with short-term traders were known for markets where the market makers dislike risk: Cespa (2002) and Cespa and Vives (2012, 2015). For market makers who are risk neutral, Cespa and Vives (Journal of Finance, 2015) say in Remark 1: "a unique equilibrium arises when prices are set by a sector of competitive and risk-neutral market makers". Their introduction says that with semi-strong efficient prices "the retrospective inference loop breaks down and a unique equilibrium obtains". Their model has two trading periods. Our example has four, so it does not contradict them.

*How we searched.* On 26 December 2026 we read the titles of the $138$ works that OpenCitations lists as citing the paper, and searched arXiv, Zenodo and the web. A second search was made by an AI session that had no part in the solution. We found no earlier answer. Some gaps remain. We could not open Chen, Liu and Liu (2021), Çetin (2021), the working paper of Chen, Huang and Zhang (2013), Avdis (2012, 2016) and Zhang (2012). Of Cespa (2002) and Cespa and Vives (2012) we read the working papers and not the published texts. The list of citing works at OpenAlex was not read.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
