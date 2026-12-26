# A broker who seeks profit can destroy nearly all gains from trade

Does a broker who seeks the greatest profit always leave traders a fixed share of what trade could bring?

*Who asked.* Ilya Hajiaghayi, MohammadTaghi Hajiaghayi, Gary Peng and Suho Shin, Gains-from-Trade in Bilateral Trade with a Broker, [arXiv 2410.17444](https://arxiv.org/abs/2410.17444), version 2 of 8 January 2025, page 26, Section 5 (published at SODA 2025):

"First of all, it remains as a major open problem whether a constant-factor approximation is possible for more general classes of distributions (in particular for regular and one-sided MHR distributions) when the broker runs an optimal posted-pricing mechanism."

*The answer.* No, for both classes. The distribution that shows it is from the proofs of the paper itself, the same for buyer and seller.

*What it means for prices and markets.* A broker stands between one buyer and one seller, names a price to each and keeps the difference. The broker does not know what the thing is worth to either, only how likely each value is. If rare buyers with very high values are what brings in the most, the broker sets the price for buyers so high that hardly anybody trades. The trades that are lost would each have brought something, and together they are nearly all there is to gain. The authors proved that this cannot go too far if high values get rare fast enough on both sides. The theorem says that it can go as far as one likes when this holds on one side only, or when only the usual condition for good pricing (regularity) holds.

*An example with invented figures.* A thing is worth between $1$ and $2{,}000$ to the buyer and to the seller, and values above $x$ have the chance $1/x$ for every $x$ up to $1{,}000$. The remaining chance, one in a thousand, is spread evenly above. The broker with the greatest profit asks about $1{,}016$ from the buyer and offers about $32$ to the seller. On average trade then brings $1.43$, and $6.41$ would be possible: $22$ percent. If the values go up to two million in the same way, it is $11$ percent, and with two million million $5.5$ percent.

*The exact theorem.* Buyer and seller draw their values $v$ and $c$ independently from the same distribution. The broker chooses $p$ and $q$ with the greatest expected profit $(p-q)P(c\le q)P(v\ge p)$, and trade takes place if $v\ge p$ and $c\le q$. For every $\varepsilon\gt 0$ there is a distribution with a density such that a best pair of prices exists and, for every best pair, the mean of $v-c$ over the trades that take place is less than $\varepsilon$ times the mean of $\max(v-c,0)$. The distribution is regular for buyers and for sellers and has a monotone hazard rate (MHR) on the seller's side. Its mirror image does the same with a monotone hazard rate on the buyer's side.

*One-sided MHR.* The paper does not define the words. They can mean that a common distribution meets the condition on one side only, or that one of two traders meets it and the other is only regular. The theorem answers both.

*What it does not say.* If both sides have a monotone hazard rate, the authors prove that a fixed share is left, and this stands.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `Broker.no_constant_factor`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/hajiaghayi-broker-regular-mhr-gft/Main.lean`. The figures of the example were computed apart from Lean.

*Known before.* The distribution is the one that the authors use in their Theorems 1.9 to 1.11. Theorem 1.11 has the same conclusion for a broker who may use any mechanism and not only two prices, and Theorem 1.10 for a regular buyer and a seller whose value is known. The best pair of prices, which the question is about, is another case.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at both versions on arXiv, at a later paper of the group ([arXiv 2603.03016](https://arxiv.org/abs/2603.03016)), at Zenodo, and at the web by title, authors and topic. We found no earlier solution. The text of the proceedings was not opened. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
