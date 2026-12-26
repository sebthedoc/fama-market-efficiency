# A market for lemons that never closes gives nobody more than one day of trade

Does a market for goods of unknown quality that never closes do better than one day of trade?

*Who asked.* Diego Moreno and John Wooders, Dynamic markets for lemons: Performance, liquidity, and policy intervention, Theoretical Economics 11, 2016, 601 to 639 ([10.3982/TE1631](https://doi.org/10.3982/TE1631)), page 617, footnote 8. DME stands for decentralized market equilibrium, and $T$ is the number of dates at which the market is open:

"In fact, we conjecture that payoffs are competitive in all DME. This conjecture is based on the idea that in all DME buyers make negligible price offers with positive probability at every date, which implies that their payoff would diverge if it was positive. Proving this conjecture requires establishing versions of Lemmas 1 and 2 when $T=\infty$. (The proofs of these lemmas for $T\lt\infty$ involve backward induction arguments that break down when $T=\infty$.)"

Sellers know whether their good is of high or of low quality. Buyers do not. At the start good quality is so rare that an average good is worth less to a buyer than a good one costs its seller. So in a competitive market of one day only the bad goods are traded, at the price a bad good is worth to buyers. This is the classic market for *lemons*. In the model of Moreno and Wooders there are many dates. At each date a buyer meets a seller with the chance $\alpha$ and names a price, and the seller accepts or waits. Waiting is costly, as gains at the next date count only with the factor $\delta\lt1$. Bad goods leave sooner, so with time the goods that are left get better on average, and good ones can be traded too.

*The answer.* Yes, under the two conditions (F.1) and (F.2) that the authors assume in the section that the footnote closes. In every equilibrium of the market that is open for ever, buyers gain nothing, sellers of high quality gain nothing, and a seller of low quality gains the difference between the worth of a bad good to buyers and its cost. These are the payoffs of the competitive market of one day. If (F.2) is dropped, the statement is false: we give a market and an equilibrium with other payoffs.

*What it means for prices and markets.* One could hope that time solves the problem of hidden quality. It does bring good goods to the market. The theorem says that all the gain from this is used up by the waiting. The value of trade at the first date is the same as if the market had closed after one day, in every equilibrium and not only in those that the authors construct. For this it is needed that meetings are frequent and that waiting costs little. When meetings are rarer, buyers can gain at the first date, because sellers of bad goods cannot count on meeting another buyer soon and accept less. In our example what the buyers gain there is less than what these sellers lose.

*An example with invented figures.* Of $20$ cars $9$ are good and $11$ are bad. In thousand euros, a good car is worth $20$ to a buyer and $11$ to its seller, and a bad one $2$ and $1$. An average car is worth $10.1$ to a buyer, less than the $11$ a good seller asks. In a competitive market of one day only the bad cars are sold, for $2$ each. The gain is $11$ in all, out of $92$ that would be possible. Now let the market stay open. A buyer and a seller meet with a chance of $90$ percent a day, and a gain tomorrow counts $90$ percent of a gain today. Both conditions hold. By the theorem the gains in every equilibrium, valued at the first day, are again $11$. One equilibrium is this. On the first day about a fifth of the buyers offer $2$ and the others an amount that nobody accepts. Then half of the cars that are left are good. From the second day on $1.4$ percent of the buyers offer $11$, which every seller accepts, and the others again offer too little. So all cars are sold in the end, but so slowly that nobody is better off.

*The exact theorem.* Let the values and costs satisfy $u^H\gt c^H\gt u^L\gt c^L\ge0$. Let the share $q$ of high quality at the start satisfy $0\lt q\lt1$ and $qu^H+(1-q)u^L\lt c^H$, and let $0\lt\alpha\le1$ and $0\lt\delta\lt1$. Put $\bar{\rho}=\frac{u^L-c^L}{c^H-c^L}$. The conditions are

$$
\text{(F.1)}\quad\frac{\bar{\rho}}{\alpha\delta}\lt\min\left(\frac{c^H-u^L}{(1+\alpha\delta)(1-\delta)(c^H-c^L)},1\right),
$$

$$
\text{(F.2)}\quad\frac{c^H-c^L}{u^H-c^L}\lt\frac{\left(1-\frac{\bar{\rho}}{\delta}\right)q}{\left(1-\frac{\bar{\rho}}{\delta}\right)q+(1-\alpha)(1-q)}.
$$

- If both hold, then in every equilibrium with $T=\infty$ the values at the first date are $0$ for buyers, $0$ for sellers of high quality and $u^L-c^L$ for sellers of low quality.
- There is a market in which (F.1) holds and (F.2) fails, and which has an equilibrium with the value $\frac{3}{16}$ for buyers and $\frac{1}{2}$ for sellers of low quality, where $u^L-c^L=1$.

Offers may be mixed: at each date they can have any distribution on the amounts from zero up, with a finite mean. An equilibrium is defined as in the paper. The value of a trader solves the paper's equation from one date to the next, and $\delta^nV_{t+n}$ tends to zero as $n$ grows. The last condition holds for the value of every bounded problem, and it only says what is meant by the value when there is no last date.

*What it does not say.* The footnote says "all DME" and does not repeat the two conditions. We read it with them, since it belongs to a section that assumes them and Lemma 2, which it names, needs them. So our example without (F.2) is not a refutation of the authors. It shows that their condition is needed for the general statement. We do not say what happens in every market in which (F.2) fails. The theorem is about the values at the first date, not about how fast goods are sold, which differs between equilibria.

*Lean.* The theorems to read are `payoffs_competitive` and `F2_needed` in [Main.lean](Main.lean). Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/moreno-wooders-lemons-infinite-horizon/Main.lean`. The theorem `F1_F2_together` shows that both conditions can hold at once. The file starts from the definition of an equilibrium in the paper.

*Known before.* The model, the two conditions, the result for a finite number of dates and a whole family of equilibria with competitive payoffs when $T=\infty$ are from Moreno and Wooders. The market for lemons goes back to Akerlof (1970). In other models of repeated trade the payoffs are competitive only in the limit as frictions vanish (Moreno and Wooders 2010), or not even then (Blouin 2003).

*How we searched.* On 26 December 2026 we went through the $24$ works that OpenCitations lists as citing the paper, the supplement of the paper, where the lemmas are proved for finitely many dates only, and the list of papers of John Wooders of October 2026. The search was made by an AI session that had no part in the solution. We found no earlier answer. One gap remains that matters: Heng Liu, Deadlines in the market for lemons (Economic Theory Bulletin, 2020), could not be opened.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
