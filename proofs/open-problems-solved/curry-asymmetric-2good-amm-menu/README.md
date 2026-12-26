# A market maker in two goods should also sell one good alone

Is the conjectured list of offers the best for a market maker in two goods?

*Who asked.* Michael J. Curry, Zhou Fan and David C. Parkes, Optimal Automated Market Makers: Differentiable Economics and Strong Duality, [arXiv 2402.09129](https://arxiv.org/abs/2402.09129), version 1 of 14 February 2024, page 16, Section 5.3:

"The resulting mechanisms display an interesting range of behavior and we conjecture they are optimal."

For one of the cases they work out the offers by formulas, in Table 3. This is the list that we treat. The version published at WINE 2025 still calls it conjectured and shows that it earns at least $96.28$ percent of the most that is possible.

*The answer.* The list of Table 3 is not the best. With one more offer, one unit of the first good for $4/5$, it earns strictly more and keeps all conditions of the paper.

*What it means for prices and markets.* A market maker in two goods need not name one price for each. It can offer pairs, swaps and single goods, each at its own price, and each new offer draws some traders away from the others. The authors let a computer learn such lists and then guessed the exact form of one. In it the market maker buys single goods, but sells them only as a pair or in a swap. The theorem says that it should also sell a single good. The new offer costs something, because some traders who took a dearer deal now take this one. It gains more from traders who took nothing before.

*An example with invented figures.* This is the case of the paper. A trader holds each good to be worth something from $0$ to $1$, with even chances. The market maker holds each to be worth $1/3$. By Table 3 it sells the pair for about $1.231$ and gives one good for the other against about $0.437$. A trader who holds the goods to be worth $0.82$ and $0.41$ finds nothing here and leaves. With the new offer they buy the first good for $0.80$, and the market maker gains $0.80-0.33=0.47$. A trader with $0.90$ and $0.40$ used to buy the pair, which brought $0.56$, and now takes the single good, which brings $0.47$. Over all traders the profit rises from $0.30334$ to $0.30346$ on average.

*The exact theorem.* A trader has values $(x,y)$, uniform on $[0,1]^2$. A trade $(a_1,a_2,t)$ gives them $a_1$ and $a_2$ units of the two goods, each from $-1$ to $1$, for the payment $t$. The trader gains $a_1x+a_2y-t$ and the market maker $t-(a_1+a_2)/3$. A mechanism names a trade for every pair of values. It must be such that nobody gains by naming false values, that nobody loses, and that a trader with values $(1/3,1/3)$ gains nothing.

The list of Table 3 has these trades: none; selling one unit of either good for $1/9$; selling one of each for $(2+\sqrt{2})/9$; one good against the other, either way, with a payment of $p\approx 0.4374$; and buying one of each for $g\approx 1.2313$, where $p$ and $g$ stand for the formulas of the paper. Take any mechanism that gives each trader a best trade from this list, with ties settled in any measurable way. Then there is a mechanism that meets all the conditions and has a strictly higher mean profit.

*What it does not say.* It does not say which list is the best. By our computation, a list with both goods for sale alone at $7/9$ earns $0.30378$; that it is the best is not shown. The other mechanisms that the authors conjecture to be optimal are not touched.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `CurryFanParkes.not_optimal`; `table3_improved` has the better mechanism. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/curry-asymmetric-2good-amm-menu/Main.lean`. Lean uses the formulas of Table 3. In arXiv version 1 the decimals beside them are different ($0.3143$ and $1.2413$). By our computation, which is not in Lean, a list with those decimals earns less still. The figures of the example were computed apart from Lean.

*Known before.* The model, the conditions and the list are the work of the authors. They found their list by asking that gains and losses balance in each region of values. That this alone does not make a list the best is known from Daskalakis, Deckelbaum and Tzamos (*Econometrica*, 2017), whom they cite; we did not open that article.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They read arXiv version 1, the published text on a page of one author's university, a survey of 2025 by two of the authors and others, and works that cite the paper, and searched the web by title, authors and topic. We found no earlier solution. Not opened: the publisher's own copy and Bichler and Parkes (2025). OpenAlex and Google Scholar did not give their lists.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
