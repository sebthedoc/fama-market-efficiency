# A bet that another one beats is never the best to add

Building a set of bets one by one, may one skip every bet that another one beats?

*Who asked.* Ruslan Tepelyan and Daniel Lam, Efficient Multivariate Kelly Optimization Reveals Sigmoidal Scaling Laws, [arXiv 2604.24723](https://arxiv.org/abs/2604.24723), version 2 of 29 April 2026, page 6, footnote 4:

"We conjecture that at each step we only need to consider a lottery for possible inclusion if it is undominated in the sense that there is no other remaining lottery with both a higher Sharpe ratio and a higher expected return."

*The answer.* The conjecture is right at every step. It is enough that the other bet is at least as good on both counts and better on one.

*What it means for prices and markets.* Somebody who wants their money to grow as fast as possible in the long run chooses stakes by the mean of the logarithm of wealth. With many independent bets on offer it is common to add one bet at a time and to set all stakes anew after each. To find the best next bet one would have to try every one that is left. The theorem says that many need no trial. If another bet has the higher average gain and also the higher Sharpe ratio, that is, average gain divided by its spread, the beaten bet can be left aside. This holds whatever is held already. With wealth that is already spread over other bets one might have thought that a poor bet could fit in better than a good one. Among independent bets of this kind it cannot.

*An example with invented figures.* A bettor already holds one bet that doubles the stake or loses it, with a chance of $60$ percent to win. Two others are free. The first pays two for one with a chance of one half: the average gain is $0.50$ for each unit staked, and the Sharpe ratio $0.33$. The second pays one and a half for one with a chance of two thirds: $0.67$ and $0.57$. So the second beats the first. With all stakes set anew, the logarithm of wealth grows by $0.077$ a round with the first and by $0.160$ with the second.

*The exact theorem.* A bet pays $b\gt 0$ for each unit staked with probability $p$ and loses the stake otherwise, and $p(1+b)\gt 1$, so that its average gain $\mu=p(1+b)-1$ is positive. Its Sharpe ratio is $\mu/\sigma$ with $\sigma^2=p(1-p)(1+b)^2$. All bets are independent. Stakes are zero or more and sum to less than the whole wealth, and the rest is kept. For a finite set $S$ of bets let $G(S)$ be the greatest mean of the logarithm of wealth after one round.

Let $L_1$ and $L_2$ be two bets outside $S$, where $L_2$ has at least the average gain and at least the Sharpe ratio of $L_1$, and more of one of them. Then $G(S\cup L_1)\lt G(S\cup L_2)$. The set $S$ may be empty.

*What it does not say.* Adding one bet at a time need not lead to the best set of a given size, and nothing is said about that. Bets that depend on each other, or that have more than two outcomes, are outside the theorem.

*Lean.* The file is [Main.lean](Main.lean). The theorem in the words of the conjecture is `G_snoc_lt_of_strict_dominated`, and the one with equality in one of the two is `G_snoc_lt_of_dominated`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/kelly-undominated-lottery/Main.lean`. The figures of the example were computed apart from Lean.

*Known before.* The answer can be drawn from an older theory, although we did not find that anybody had done so. If two such bets have the same average gain, the one with the higher Sharpe ratio is less spread out, and everybody who shuns risk prefers it (second order stochastic dominance: Hadar and Russell, 1969; Rothschild and Stiglitz, 1970). If they have the same Sharpe ratio, a smaller stake on the better one gives the same mean and spread, and dominance of the third order (Whitmore, 1970) decides. The proof here does not use that theory.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at both versions of the paper, at other papers of the authors on arXiv, at Zenodo, and at the web by title, authors and topic. We found no earlier proof of the conjecture. Not opened: the articles of 1969 and 1970. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
