# How much of the winners' value a pay-your-bid auction takes in

How much of the winners' value does an auction take in when everybody pays their own bid?

*Who asked.* Yotam Gafni and Aviv Yaish, Discrete & Bayesian Transaction Fee Mechanisms, [arXiv 2210.07793](https://arxiv.org/abs/2210.07793), version 5 of 22 May 2024, page 12, Remark 5.13 (also in the proceedings of MARBLE 2024):

"We conjecture that Claim 5.12 generally holds for any B. However, proving it for an arbitrary block size requires proving a general non-holonomic identity, which is outside the scope of our work."

Claim 5.12 says that with $n$ bidders and $B\le 10$ places the seller gets on average at least the share $(n-B)/n$ of the winners' value.

*The answer.* The conjecture is right for every number of places $B$ below the number of bidders $n$. With as many places as bidders the share named is zero, and there is nothing to show.

*What it means for prices and markets.* Bonds, power and room in a block of a blockchain are sold in auctions in which the highest bids win and each winner pays what they bid. Everybody then bids less than the thing is worth to them, and the less competition there is, the lower they bid. The theorem says how much this can cost the seller, if the values are spread evenly: with twice as many bidders as places, at least half of the winners' value still goes to the seller, and with ten times as many, at least nine tenths. The number of places alone does not matter, only its share in the number of bidders.

*An example with invented figures.* Four people bid for two places. The places are worth $0.90$, $0.70$, $0.50$ and $0.20$ to them. Each knows only their own value, and that the others' lie anywhere from $0$ to $1$ with equal chance. In the equilibrium they bid about $0.488$, $0.416$, $0.313$ and $0.131$. The first two win and pay $0.903$ together, for places that are worth $1.60$ to them. That is a share of about $0.56$, above the $(4-2)/4=0.50$ of the theorem.

*The exact theorem.* There are $n$ bidders and $k$ places with $1\le k\lt n$. The values are independent and uniform on $[0,1]$. The $k$ highest bids win, and each winner pays their own bid. Let

$$
s(v)=\frac{(n-k)v}{n}\cdot\frac{P_{n,k}(v)}{P_{n-1,k}(v)},\qquad P_{m,k}(v)=\sum_{i=0}^{k-1}C(m,m-i)C(m-i-1,m-k)(-v)^{k-1-i}.
$$

Here $C(a,b)$ is the number of ways to choose $b$ things out of $a$. This is the formula of the authors. Then:

- if all others bid by $s$, no bid is better for a bidder of value $v$ than $s(v)$, whatever the rule for ties;
- $P_{n,k}(v)/P_{n-1,k}(v)\ge 1$ for $0\lt v\le 1$;
- if $V$ is the sum of the $k$ highest values and $R$ the sum of the $k$ highest bids, the mean of $R/V$ is at least $(n-k)/n$.

*What it does not say.* It is about values that are spread evenly. It does not say that this equilibrium is the only one; the paper takes that from others.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `PayAsBid.revenue_share`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/gafni-yaish-pabga/Main.lean`. The figures of the example were computed apart from Lean, in exact fractions.

*Known before.* The bids in such an auction are given by a classical formula, which goes back to Vickrey and to Weber (1983); we did not open these works. The bound can be drawn from that formula, but we found it stated nowhere. Cox, Smith and Walker (*Journal of Finance*, 1984, pages 983 to 1010) study the same auction with evenly spread values. We could not open their article, so we cannot rule out that the bound is remarked there. The formula in the form above, and the bound for at most ten places, are the work of the authors.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at the eleven works that Semantic Scholar lists as citing it (by title, and four papers in full text), and at the web by title, authors and topic. We found no earlier solution. Not opened: Cox, Smith and Walker (1984), the older books and articles on such auctions, and the text of the proceedings. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
