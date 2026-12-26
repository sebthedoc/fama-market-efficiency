# What a short price list costs, exactly

How much revenue does a short price list cost, exactly?

*Who asked.* Yaonan Jin and Yingkai Li, Coarse Price Discrimination, [arXiv 2611.29933](https://arxiv.org/abs/2611.29933), version 1 of 23 November 2026, page 23, Section 7:

"The exact constant $C_L^\star$ remains unknown for $L\ge 3$; the current bounds differ by $1/[(2L-2)(2L-1)]$."

$C_L^\star$ is the worst ratio between the best possible revenue and the revenue with at most $L$ posted prices, in the limit of a large market with scarce stock.

*The answer.* Let $p_0(u)=1$ and

$$
p_k(u)=ep_{k-1}(1)-\int_0^u p_{k-1}(t)dt .
$$

Then $C_L^\star=1+1/(ep_{L-2}(1))$ for every $L\ge 2$. For $L=3$ this is $1+\frac{1}{e(e-1)}$. The step from the pricing problem to the problem about curves that we solve is the authors' own Proposition A.1.

*What it means for prices and markets.* A shop could set a price of its own for each group of customers, but most shops use a few prices. What does this cost? If stock is scarce, a low price that wins one customer uses up goods that another would have bought. The authors showed that a few prices go a long way in a large market, whatever the differences between customers. The theorem gives the exact worst case for every length of the price list.

*An example with invented figures.* The best possible revenue of a seller is 1,000,000 euros. In the limit of a large market the best list with so many prices secures at least:

- two prices: 731,000 euros (known from the paper);
- three prices: 823,700 euros;
- four prices: 869,600 euros;
- five prices: 896,600 euros;
- ten prices: 949,200 euros.

For each length there are markets in which no more can be had.

*The exact theorem.* Let $\theta$ be a function on $(0,1]$ that does not increase and has values in $[0,1]$. Let $A(\theta)$ be its integral, and $S_j(\theta)$ the largest sum

$$
\sum_{l=1}^{j}\theta(y_l)(y_l-y_{l-1}),\qquad 0=y_0\le y_1\le\ldots\le y_j\le 1 .
$$

For every $j\ge 1$ the largest value of $A(\theta)-S_j(\theta)$ is $1/(ep_{j-1}(1))$, and it is attained. By Proposition A.1 of the paper $C_L^\star$ is one plus this value for $j=L-1$.

*What it does not say.* It is about the worst case in the limit that the paper defines, with many buyers who can each be replaced and then a growing stock. It says nothing about the loss in a given market of a given size.

*Lean.* The file is [General.lean](General.lean), and the theorem to read is `JinLiGeneral.ej_is_greatest`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/jin-li-coarse-price-exact-constant/General.lean`. Lean covers the problem about curves for every $j$. Proposition A.1 is not in Lean, and the Lean theorem does not assume it. The paper also asks that $\theta$ be continuous from the left. Lean leaves this out, which only makes the class larger, and the best curve is continuous, as the proof on paper shows.

*Known before.* The model, the reduction, the values for one and two prices and the bounds $1+1/(2L-1)$ and $1+1/(2L-2)$ are the work of the authors.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at arXiv (there is one version), at Zenodo, at work on pricing with few prices and on sums of rectangles under a curve, and at the web by title, authors and topic. We found no earlier solution. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
