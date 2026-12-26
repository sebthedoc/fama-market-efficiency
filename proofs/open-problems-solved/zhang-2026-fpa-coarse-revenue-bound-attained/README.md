# The lowest revenue of a first-price auction is approached but not reached

Can the revenue of a first-price auction with learning bidders fall to its lower bound?

*Who asked.* Linchen Zhang, Coarse Revenue Guarantee in First Price Auction and Beyond, [arXiv 2610.24901](https://arxiv.org/abs/2610.24901), version 1 of 17 October 2026, Section 7, page 25, after Theorem 4:

"Whether some other BCCE attains the bound is left open."

And in the conclusion, page 30:

"Away from common values, the paper gives only a lower bound on the guarantee, and it is not known whether the bound is attained, or by which coupling of bids and values."

BCCE stands for Bayes coarse correlated equilibrium. Here a joint distribution of values and bids is one if no buyer would gain on average by using one fixed bid all the time instead. Bidding programs that learn from the past without regret lead to such outcomes. The seller asks for the least mean revenue over all of them, the coarse revenue guarantee. If all buyers have the same value, the paper finds it. If values differ, it proves a lower bound.

*The answer.* With two buyers and uniform values, no equilibrium reaches the bound. For one explicit prior the bound is still the exact guarantee, as an infimum: there are equilibria whose revenue comes as close to it as one likes. For which priors the bound is the exact guarantee stays open.

*What it means for prices and markets.* Bids in online auctions are often placed by programs that learn. The bound says how badly a seller can do with them. The result says that, for the prior given here, the bound cannot be improved, so a seller who counts on more counts on something that need not hold. It also shows what the bad case looks like: with low values the two bids are almost equal and almost nothing, and the buyer who wants the good more wins by a tiny margin.

*An example with invented figures.* The value of each buyer is uniform between $0$ and $100$ euros. If the first value is above $80.14$ euros, the second is the same. If it is below, the two values add up to $80.14$ euros. The mean of the higher value is $66.06$ euros. The bound on the mean revenue is $1.83$ euros. Now let the buyers bid as follows. If the values differ, the buyer with the higher value bids $10$ cents and the other nothing. If they are the same, both bid the same amount, which rises with the value: at the value of $90$ euros it is $9.42$ euros. Neither buyer gains by a fixed bid. The mean revenue is $1.93$ euros, $10$ cents above the bound. With a margin of $1$ cent instead of $10$ it is $1$ cent above the bound. With no margin at all both would bid nothing when the values differ. Then each would win half the time, and the good would no longer go to the one who wants it more.

*The exact theorem.* Two buyers have values $v_1,v_2$, each uniform on $[0,1]$, with any joint distribution. They bid $a_1,a_2\ge0$. The higher bid wins and is paid, and equal bids win with the chance $\frac{1}{2}$ each. Let $m_2$ be the mean of the higher value, and let

$$
R(K)=\int_0^1\frac{\max(q^2/2-K,0)}{q}dq.
$$

Let $\tilde{K}$ with $0\lt\tilde{K}\lt\frac{1}{2}$ solve $m_2-2\tilde{K}=R(\tilde{K})$. The bound is $R(\tilde{K})$. In every equilibrium the mean revenue is at least $R(\tilde{K})$. If $m_2\gt\frac{1}{2}$, that is, if the values are not always equal, it is strictly more.

Now let $w$ in $(\frac{2}{3},1)$ solve $2w^2(1+\log w)=1$, about $0.8014$, and let $v_2=w-v_1$ if $v_1\le w$ and $v_2=v_1$ if $v_1\gt w$. For this prior $\tilde{K}=\frac{w^2}{2}$, and for every $\eta\gt0$ there is an equilibrium with a mean revenue below $R(\tilde{K})+\eta$.

*What it does not say.* For which priors the bound is the exact guarantee stays open, also for two buyers with independent uniform values. That no equilibrium reaches the bound is shown in Lean for uniform values only; for the other distributions of the paper's Assumption 1 the same argument is on paper. Three or more buyers are not treated.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `theorem4_lower_bound_unif_n2`, `exact_attainment_impossible_n2` and `pooling_reversal_exact_crg_infimum`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/zhang-2026-fpa-coarse-revenue-bound-attained/Main.lean`. The auction, the condition on fixed bids for both buyers and the uniform distribution are defined in the file, and the lower bound is proved there for this case. The solution $\tilde{K}$ is taken as given in the first two theorems.

*Known before.* The auction, the notion of the guarantee, the lower bound (Theorem 4) and the remark that identical bids do not reach it are the work of Zhang. The idea of giving the buyer with the higher value a tiny margin is in the paper too (page 24). The same guarantee under a stricter notion of equilibrium is due to Bergemann, Brooks and Morris (2017). New are the proof that no equilibrium reaches the bound and the prior for which it is exact.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, which has only one version, at its references, at OpenCitations, which lists no work that cites it, at Crossref, which shows an SSRN copy and no journal version, and at Zenodo. We found no earlier solution. Semantic Scholar did not have the paper, a general web search was refused, and OpenAlex was not asked. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
