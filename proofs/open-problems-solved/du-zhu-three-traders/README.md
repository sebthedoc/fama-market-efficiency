# Three traders have only the straight demand lines

Can three traders who learn from the price trade in another way than along straight demand lines?

*Who asked.* Songzi Du and Haoxiang Zhu, Bilateral trading in divisible double auctions, [Journal of Economic Theory 167](https://doi.org/10.1016/j.jet.2016.11.001) (2017), 285-311, Section 4, page 296, after Proposition 3:

"Our proof technique does not work for this rather specific case, and it remains an open question whether nonlinear equilibria exist for {$n=3$, $\alpha\lt1$}."

Traders meet in one auction and each hands in a demand curve: how much to buy or sell at each price. One price clears the market. Each trader has a private signal about the asset. The value for a trader counts the own signal with the weight $\alpha$ and the signals of the others with the rest, so the price tells each trader something about the value. An equilibrium is here one in which nobody would change the own curve even after seeing all signals. The authors show that only straight demand lines are possible with four or more traders, and with three if $\alpha=1$.

*The answer.* No. With three traders and $\alpha\lt 1$, every equilibrium of this kind with smooth curves gives the same trades as the straight lines at all prices that clear the market. If $\alpha\le 2/3$, there is no such equilibrium at all.

*What it means for prices and markets.* In a market with few traders each one moves the price, and models of such markets mostly assume straight demand lines. One may ask whether curved demands would give other prices and another cost of trading. With three traders they do not, under the conditions named here. The price is the mean of the three signals, and how far each trader holds back is fixed. The second part says when such trading breaks down: if the own signal counts for two thirds or less, each trader reads so much from the price that no such demand curves fit together.

*An example with invented figures.* Let the own signal count for $80$ percent and each of the other two for $10$ percent. The signals of the three traders are $1$, $2$ and $3$ euros, and holding $q$ units costs a trader $q^2/4$ euros. The market clears at $2$ euros. The unit is worth $1.30$, $2.00$ and $2.70$ euros to them. The first sells $0.4$ units, the third buys $0.4$ units, and the second does not trade. The first and the third each gain $0.24$ euros. Without their influence on the price they would trade $1.4$ units each. If the own signal counts for only two thirds, the trade of $0.4$ falls to zero, and no equilibrium of this kind is left.

*The exact theorem.* The value for trader $i$ is $v_i=\alpha s_i+\frac{1-\alpha}{2}\sum_{j\ne i}s_j$, with $0\lt\alpha\lt1$ and signals in a closed interval. Who buys $q$ units at the price $p$ gets $v_iq-\frac{\lambda}{2}q^2-pq$, with $\lambda\gt0$, and a negative $q$ is a sale. The demands $x_i(p;s_i)$ are twice continuously differentiable, fall in $p$ and rise in $s_i$, and need not be the same function for all three. This is the class of Proposition 3 in the paper. For all signals there is a price $p^\ast(s)$ at which they add up to zero, and no trader gains by another price on the demand left by the other two. Then

$$
x_i(p^\ast(s);s_i)=\frac{3\alpha-2}{2\lambda}\left(s_i-p^\ast(s)\right)
$$

for all signals and all $i$. For $\alpha\le\frac{2}{3}$ no such demands exist.

*What it does not say.* Nothing is said about demands at prices that never clear the market, as in the paper. Curves with jumps or kinks are not excluded, and neither are equilibria that are best only on average over the signals of the others.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `du_zhu_three_traders` and `du_zhu_empty_of_le`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/du-zhu-three-traders/Main.lean`. The equilibrium is defined by profits, and the condition on marginal profit is proved. Smoothness is asked only where the paper asks it, for signals inside the interval.

*Known before.* The model, the cases of four or more traders and of $\alpha=1$, the straight-line equilibrium, the step from profits to marginal profits and the question are the work of Du and Zhu.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the article in the authors' copy, at Crossref, at 25 works that OpenCitations and 19 that Semantic Scholar list as citing it (by title and abstract), at the page of Songzi Du, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. The citing works were not read in full. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
