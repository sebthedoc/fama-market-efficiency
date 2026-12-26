# Honest auctions can become efficient faster as they grow

How fast can an honest auction become efficient as it grows, if each value depends on what others know?

*Who asked.* Fuhito Kojima and Takuro Yamashita, Double auction with interdependent values: Incentives and efficiency, *Theoretical Economics* 12(3), 2017, pages 1393 to 1438, on page 1424, Appendix A.3, Remark 3:

"In particular, a canonical groupwise-price mechanism can diminish the per capita inefficiency at a polynomial rate in $N$. Whether a mechanism with a better convergence rate exists is an open question."

Their rate is $O(N^{-1/6})$, where $N$ is the size of the market.

*The answer.* Yes. There is a mechanism with all the properties of theirs whose expected waste, averaged over the traders, is at most $CN^{-1/3}\log N$.

*What it means for prices and markets.* In many markets what a thing is worth to one trader depends on what others know. If a single price is formed from all reports, everybody can bend it by a false report. The authors avoid this by splitting the traders into groups and setting the price of each group from the reports of the others only. Then truth pays, but some trades that should take place do not. How large must a market be before this waste stops mattering? The theorem says: much smaller than was known. The mechanism is of the same kind, but it uses more groups as the market grows, and the proof measures better how far the traders in a group differ from the market as a whole.

*An example with invented figures.* Let a market grow a thousandfold, from a thousand traders on each side to a million. The old bound on the waste falls to a bit less than a third of what it was, the new one to a fifth. With another factor of a thousand the old one falls to a bit less than a third again, and the new one to three twentieths. In the new mechanism the number of groups grows from $10$ to $100$ and then to $1{,}000$. The constants in front of the bounds are not compared here.

*The exact theorem.* The model is that of the paper: buyers and sellers, at least $gN$ and at most $GN$ of each, who trade up to $m$ units each. Types lie in $[0,1]$ and are drawn independently, on each side with a bounded density. Values lie in $[0,1]$ and may depend on the types of all, under the conditions of the paper (single crossing, a small effect of each single other trader, and a least effect of the own type). Then there are $C$ and $N_0$, which do not depend on the market beyond the constants of these conditions, such that for every $N\ge N_0$ there is a mechanism with:

- truth is a best reply whatever the types are (ex post incentive compatible), and nobody loses by taking part;
- as many units are bought as are sold, and the mechanism never pays out more than it takes in;
- the expected difference from any competitive allocation, averaged over all traders, is at most $CN^{-1/3}\log N$.

*What it does not say.* The bound is for the average over the traders, which is the per capita inefficiency of Remark 3. In our mechanism traders with the last numbers in a group can lose more. If the numbers are drawn at random first, the same rate holds for each trader; this is shown on paper. We do not claim that the rate is the best one.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `better_rate`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/kojima-yamashita-interdependent-da-rate/Main.lean`. The paper also lets the distribution depend on one of finitely many states of the market. That this makes no difference is a step on paper.

*Known before.* The model, the idea of prices by groups and the rate $N^{-1/6}$ are the work of the authors. Andreyanov and Sadzik (*Review of Economic Studies* 88, 2021) also build honest mechanisms for such values with a small loss, for goods that can be divided or come in small units. With whole units, as here, their bound does not go to zero.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the published article, at 31 works that cite it, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Some of the citing works were seen by title or summary only. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
