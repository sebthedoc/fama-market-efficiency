# A fee that just pays for privacy does not drive informed traders away

Does a fee that pays for hiding trade directions drive informed traders away?

*Who asked.* Yuki Nakamura, The Privacy Subsidy in Glosten-Milgrom: Bid-Ask Spread and Welfare under Flip-Noise Direction Observation ([arXiv:2605.19742v4](https://arxiv.org/abs/2605.19742v4)), 31 May 2026. Remark 3 on page 6 ends:

"Privacy is therefore exactly welfare-neutral under the per-trade break-even fee, at the partial-equilibrium level (no-fee equilibrium order arrivals, with fee revenue redistributed to the LP pool). The full fee-equilibrium analysis, in which a per-trade fee may distort the informed trader's decision to participate (informed arrivals cease whenever the per-trade fee exceeds the realized gain), remains open."

A dealer sells at one price, the *ask*, and buys at a lower one, the *bid*. Some traders are informed and know what the asset is worth. The others, the *noise traders*, buy or sell at random. In the model of Glosten and Milgrom (1985) the dealer protects against the informed by the gap between the two prices, the *spread*. Here the trading system hides the direction of the trades: with some probability the dealer sees a sale as a purchase or the reverse. The dealer sets the prices from what is seen. Then the spread is too small to cover the losses. The pool of money behind the dealer (the LP pool) loses, and all traders gain. The paper calls this loss the *privacy subsidy*. A flat fee on every trade can pay for it. But an informed trader may stay out when the fee is higher than the gain, and then the prices change too.

*The answer.* We give all equilibria for every fee, for the model of the paper with one round of trade and two equally likely values. At the fee that just pays for the subsidy, all informed traders take part, and there is no other equilibrium. So the paper's conclusion holds in full equilibrium too: every trader and the dealer end with the payoffs of the market without privacy. A fee can be larger than this by a certain amount without driving anybody away. Above that, a part of the informed traders stays out, and from half the difference between the two values on all of them do.

*What it means for prices and markets.* The question is how a trading fee and the hiding of trade directions together set the bid and ask prices, and who trades at them. In this model the traders can pay for the privacy, and the informed ones, whose orders carry the information, still come. If the fee is raised further, informed traders leave, the spread shrinks, and in the end the dealer quotes one price that contains no information. So a small spread need not mean a cheap market: the fee has taken its place.

*An example with invented figures.* An asset is worth $100$ or $110$ euros with equal chance. Half of the traders are informed. One trade in four is shown to the dealer in the wrong direction. Without a fee the ask is $106.25$ euros and the bid $103.75$. An informed trader gains $3.75$ euros on a trade, and the dealer loses $1.25$ euros on average.

- A fee of $1.25$ euros pays for this loss. The informed trader still gains $2.50$ euros, so all take part and the prices stay.
- Up to a fee of $3.75$ euros all informed traders still take part.
- At a fee of $4.25$ euros only $\frac{3}{7}$ of them do. The spread falls from $2.50$ to $1.50$ euros, and an informed trader gains exactly the fee.
- From $5$ euros on none of them trades. The dealer buys and sells at $105$ euros.

*The exact theorem.* The value is $v_L$ or $v_H$ with probability $\frac{1}{2}$ each, and $\Delta=v_H-v_L\gt0$. A trader who arrives is informed with probability $\mu\in(0,1)$ and takes part with probability $q$. A noise trader always trades, on each side with probability $\frac{1}{2}$. The dealer sees the wrong direction with probability $\eta\in\left[0,\frac{1}{2}\right]$. The ask and the bid are the expected values after a seen purchase and a seen sale, given the $q$ that is expected. Every trade costs the fee $f\ge0$. An equilibrium is a $q$ that is a best choice for the informed at the prices it leads to. Let

$$
f_1=\frac{1-\mu(1-2\eta)}{2}\Delta,\qquad f_2=\frac{\Delta}{2}.
$$

For $\eta\lt\frac{1}{2}$ there is exactly one equilibrium for every fee:

$$
q=1\text{ if }f\le f_1,\qquad q=\frac{1-\mu}{\mu}\cdot\frac{\Delta-2f}{2f-2\eta\Delta}\text{ if }f_1\lt f\lt f_2,\qquad q=0\text{ if }f\ge f_2.
$$

For $\eta=\frac{1}{2}$ it is $q=1$ below $f_2$ and $q=0$ above, and at $f=f_2$ every $q$ is an equilibrium. The dealer breaks even in equilibrium at exactly one fee, $f=\mu\eta\Delta$. It lies below $f_1$ by $\frac{1-\mu}{2}\Delta$, so $q=1$ there.

The informed trader knows the value, so the probability of taking part could differ between $v_H$ and $v_L$. In every equilibrium the two are the same, so nothing is left out.

*What it does not say.* Noise traders pay the fee and always trade, as in the paper. They lose money, so if they could choose they would stay out. The prices expect the share of informed traders that is right in equilibrium. The paper does not say what happens to the prices when informed traders leave, and this is our reading. For the fee $\mu\eta\Delta$ it makes no difference: at the prices for full participation the gain after the fee is also $\frac{1-\mu}{2}\Delta\gt0$. The two values are equally likely, and there is one round. Unequal chances, which the paper leaves to future work in its Remark 4, are not treated. We claim no error in the paper.

*Lean.* The theorems to read are `fee_eq_unique_full`, `fee_eq_unique_mixed`, `fee_eq_unique_shutdown` and `fee_eq_eta_half` for the equilibria, and `breakeven_fee_no_distortion` and `breakeven_fee_unique` for the fee that pays for the subsidy, all in [Main.lean](Main.lean). An equilibrium is defined in `IsFeeEquilibrium`, and the prices follow from Bayes' rule in `askQuote` and `bidQuote`. `reader_symmetric` says that the informed take part equally often for both values. The conditional probabilities are written out, and the file has no probability space. Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/nakamura-2026-gm-full-fee-equilibrium/Main.lean`.

*Known before.* The model, the spread, the subsidy $\mu\eta\Delta$ and the payoffs with all informed traders present are from the paper, and the market without privacy is from Glosten and Milgrom (1985). That costs of trading can keep informed traders away, and that prices then adjust, is a known idea. Without the hiding, that is for $\eta=0$, our formulas describe that market with a fixed cost for each trade, and we do not claim that case as new. A later paper by Nakamura, The Privacy Subsidy in Market Microstructure ([arXiv:2609.10543v1](https://arxiv.org/abs/2609.10543v1)), does not settle the question. Its fee results are for the model of Kyle, and it says on page 18: "the full fixed-point fee equilibrium is left to future work".

*How we searched.* On 26 December 2026 we looked at the newest version of the paper and at the later paper. A second search was made by an AI session that had no part in the solution. It covered arXiv, DataCite, Zenodo and the web, also for older work on transaction taxes, fixed trading costs and costly information in the same kind of model. We found no earlier answer. Older work was judged mostly from summaries and not from the full texts. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
