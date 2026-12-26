# After a market order the price need not overshoot

Does the price always jump too far after a large market order and then come back?

*Who asked.* Ioanid Roşu, A Dynamic Model of the Limit Order Book, Review of Financial Studies 22(11), 2009, 4601 to 4641 ([10.1093/rfs/hhp011](https://doi.org/10.1093/rfs/hhp011)). Footnote 34 on page 4621 says:

"The price overshooting result probably holds under no restrictions, but I was not able to prove it in full generality."

Patient sellers wait in a *limit order book*. Each has named a price for one unit, and waiting costs them something. Impatient buyers arrive at random times and buy one, two or more units at once, up to $k$. New sellers arrive at random times too. A buyer who takes $i$ units takes the $i$ lowest offers. So the lowest offer that is left jumps up at once: this rise is the *temporary price impact*. Then the sellers who are left see that fewer of them compete, and they change their offers. The rise of the lowest offer from before the order to after this change is the *permanent price impact*. The price *overshoots* if the temporary impact is larger than the permanent one, so that it falls back a little. The article states this for the case in which orders for one unit arrive much more often than larger ones, and the footnote is about dropping this condition.

*The answer.* Overshooting does not hold without restrictions.

- With orders for one and for two units that arrive equally often there is an exact example in which the price does the opposite: it jumps a little at once and then goes on rising.
- This is not a rare case. If the arrival rates of all order sizes are equal, no order size overshoots, whatever the number of sellers in the book. The same holds more generally, under a condition on the sizes that is given below.

*What it means for prices and markets.* It is often said that the price moves too far when a large order comes and then partly returns. A trader who believes this waits for the price to come back. In this model it depends on the size of the order and on how often still larger ones come. Two things push the price up. The offers further up in the book wait for larger orders, and the next of them is now the lowest: this is the jump at once. And when a seller has gone, those who are left have less competition, and all of them ask for more. If large orders are common, the second effect is the greater one, and the price keeps rising. In the example below, where orders are for one or two units and three sellers are in the book, the second effect is the greater one whatever the arrival rates are. The rates matter when larger orders are possible. This is a statement about the model. We do not say which case holds in a real market.

*An example with invented figures.* This is the example of the theorem. Buyers of one unit and buyers of two units each arrive once per hour on average, and new sellers four times per hour. Waiting costs a seller one euro per hour. There is room for three sellers. Prices are counted in euros above some base price. The most that a buyer pays is $2$, and a seller can always leave for $0.625$. With three sellers in the book the lowest offer is $0.875$ and the next one is $1$. Now somebody buys one unit. The lowest offer jumps from $0.875$ to $1$, so the temporary impact is $0.125$. Then the two sellers who are left change their offers, and the lowest one becomes $1.50$. So the permanent impact is $0.625$, five times the temporary one.

*The exact theorem.* Let orders for $i$ units arrive at the rate $\mu_i\gt0$, $i=1,\ldots,k$, and sellers at the rate $\mu\gt\sum_ii\mu_i$. Let $f_m$ be what a seller can expect in the book with $m$ sellers, with $f_m=A$, the highest price, for $m\le0$. The article gives equations for these numbers, its system (14), and shows that they describe an equilibrium (its Theorem 2). The $i$-th lowest offer with $m$ sellers is the average

$$
a^i(m)=\frac{\sum_{j=i}^k\mu_jf_{m-j}}{\sum_{j=i}^k\mu_j}.
$$

The temporary and the permanent impact of an order for $i$ units are

$$
I_m(i)=a^{i+1}(m)-a^1(m),\qquad J_m(i)=a^1(m-i)-a^1(m).
$$

- *The example.* For $k=2$, $\mu=4$, $\mu_1=\mu_2=1$, waiting cost $1$ and at most $3$ sellers there is an exact solution of the system (14) with $f_1=1$, $f_2=\frac{3}{4}$, $f_3=\frac{5}{8}$ and $A=2$. It has $I_3(1)=\frac{1}{8}$ and $J_3(1)=\frac{5}{8}$.
- *A general rule.* Suppose that $f_m$ does not increase with $m$ and that the number $\frac{\mu_i}{\mu_i+\cdots+\mu_k}$ does not decrease when $i$ grows. This number is the chance that an order which is for at least $i$ units is for exactly $i$. Then $I_m(i)\le J_m(i)$ for every $m$ and every $i\lt k$. Equal rates have this property.
- *The largest size but one.* For all arrival rates, if the book has room for at least $k+1$ sellers and holds $k+1$, then $I_{k+1}(k-1)\lt J_{k+1}(k-1)$.

*What it does not say.* We do not say for which arrival rates prices overshoot. The general rule takes from the article that $f_m$ does not increase with $m$; the example and the last statement do not need this. The article also has a market with buyers and sellers on both sides of the book, which we do not treat. Whether prices overshoot in real markets is a question for data, and our result says nothing about it.

*Lean.* The theorems to read are `footnote34_false`, `example_prices`, `never_overshoots` and `no_overshooting` in [Main.lean](Main.lean). Lean 4.36.0 with Mathlib accepts the file (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/rosu-2009-price-overshooting/Main.lean`. The file starts from the system (14), the formula for the offers and the two definitions of price impact. That a solution of (14) is an equilibrium of the trading game is a theorem of the article and is not in the file.

*Known before.* The model, the equations and the two measures of price impact are from the article. That the price often moves back a little after a large trade has been observed in data for a long time, and this is not touched. Bressan and Facchi (2013) have formulas for the price impact of an order of random size in another model, in which the sellers make their offers once.

*How we searched.* On 26 December 2026 we read the titles of the $383$ works that OpenCitations lists as citing the article, searched the later papers of the author and two earlier versions of the article, and looked further at the theoretical works nearest to the subject. A second search was made by an AI session that had no part in the solution. We found no earlier answer. Some gaps remain: Bressan and Facchi (2013) was read as an abstract only, several citing works were seen only by title, OpenAlex was not read, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
