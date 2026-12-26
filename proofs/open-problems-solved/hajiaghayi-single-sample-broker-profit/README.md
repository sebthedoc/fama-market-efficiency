# A broker who prices from one sample can miss almost all of the profit

Does a broker who sets prices from one past value of each side always earn a fixed share of the best profit?

*Who asked.* MohammadTaghi Hajiaghayi, Gary Peng and Suho Shin, Single-Sample Bilateral Trade with a Broker, [arXiv 2603.03016](https://arxiv.org/abs/2603.03016), version 1 of 3 March 2026 (WWW 2026), Section 5, page 19:

"First, it remains open whether our mechanism achieves a constant approximation to the optimal profit for general problem instances."

A broker stands between a buyer and a seller, names a price to each, and keeps the difference if both agree. What the good is worth to the buyer and what it costs the seller is drawn from two distributions. The broker of the paper does not know them. The broker has seen only one earlier value from each side, and names these two values as the prices. If both distributions are the same, a second version of the rule takes the higher value as the price for the buyer and the lower one for the seller (footnote 7). For distributions with a monotone hazard rate the paper shows that this earns a fixed share of the best possible profit. It asks whether this holds in general.

*The answer.* No. There are bounded and continuous distributions, the same for buyer and seller, for which the share is as small as one likes. This holds for both versions of the rule.

*What it means for prices and markets.* A broker lives on the spread between two prices. If large differences in value are rare, one past value of each side almost never shows them. The prices then lie close together, and the broker earns next to nothing, while a broker who knows the distributions sets the spread for the rare case and earns well. So a rule that learns from a single past value needs some assumption on the distributions, such as the one in the paper. The result is about one sample and says nothing about brokers with more data.

*An example with invented figures.* With a chance of $90$ percent a value lies between $0$ and $1$ euro, and with $10$ percent between $100$ and $101$ euros, for buyer and seller alike. A broker who knows this offers the seller $1$ euro and asks the buyer for $100$. Both agree with a chance of $9$ percent, and the broker earns $8.91$ euros in the mean. The broker who knows one value of each side earns $0.42$ euros in the mean with the second version of the rule, and $0.21$ with the first. If the rare case has a chance of $1$ percent, and the values in each group lie within one cent, the shares are $0.51$ and $0.26$ percent.

*The exact theorem.* The prices $p$ for the buyer and $q$ for the seller earn

$$
\text{Pro}(p,q)=(p-q)(1-F(p))G(q)\quad\text{if }q\le p,
$$

and nothing otherwise. Here $F$ is the distribution function of the buyer's value and $G$ that of the seller's cost. For $0\lt\varepsilon\lt\frac{1}{2}$ let $F=G$ be the distribution that is uniform on $[0,\varepsilon^2]$ with the chance $1-\varepsilon$ and uniform on $[1,1+\varepsilon^2]$ with the chance $\varepsilon$. Let $p$ and $q$ be independent samples from it. For every $c\gt0$ there is such an $\varepsilon$ with

$$
E[\text{Pro}(p,q)]\lt c\cdot\text{Pro}(1,\varepsilon^2),
$$

and the same holds with $E[\text{Pro}(\max(p,q),\min(p,q))]$ on the left. The best profit is at least $\text{Pro}(1,\varepsilon^2)$, since a broker may always name fixed prices.

*What it does not say.* The bounds of the authors under a monotone hazard rate stand. We do not say what weaker assumption would be enough. Rules with more than one sample from each side are not treated.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `no_constant_approx_mechAsym` for the first version of the rule and `no_constant_approx_mechSym` for the second. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/hajiaghayi-single-sample-broker-profit/Main.lean`. The profit is defined there as the double integral over both samples. Two things are on paper: that the best profit is at least that of fixed prices, which the paper says too, and that the distribution function in the file is the integral of its density.

*Known before.* The rule, its bounds and the question are the work of Hajiaghayi, Peng and Shin. Prices from a single sample go back to Dhangwatnotai, Roughgarden and Yan (2010, 2015), for one seller and buyers, and Huang, Mansour and Roughgarden (2018) treat more samples there. That one sample is not enough without an assumption on the distribution is known in that one-sided case. New is the statement for a broker between two sides.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, which has only one version, at later work of the authors, at summaries of the papers on one-sided pricing named above, whose full texts were not opened, at Zenodo and at the web by title, authors and topic. We found no earlier solution. OpenAlex and Semantic Scholar refused, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
