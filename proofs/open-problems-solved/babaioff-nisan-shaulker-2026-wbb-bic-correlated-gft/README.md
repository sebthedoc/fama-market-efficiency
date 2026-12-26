# Burning money cannot guarantee a share of the gains from trade when values are correlated

Can burning money save a constant share of the gains from trade when values are correlated?

*Who asked.* Moshe Babaioff, Noam Nisan and Ariel Shaulker, The Power and Limits of Money Burning in Bilateral Trade, [arXiv 2611.05505](https://arxiv.org/abs/2611.05505), version 1 of 3 November 2026, below Table 2, page 7:

"For BIC mechanisms, SBB mechanisms already guarantee a constant fraction of the first-best in all entries except for the gains-from-trade with correlated values. Whether money burning can help to approximate the first-best in this case is an interesting open question."

A seller has a good and a buyer may want it. Each knows only their own value. A rule asks both for their values and then says whether they trade, what the buyer pays and what the seller gets. BIC means that telling the truth is best for each on average, given that the other does so. Nobody may lose on average by taking part. SBB means that the seller gets just what the buyer pays. The question is about rules that may burn money: the buyer may pay more than the seller gets, but never less, for every pair of values. The first best is trade whenever the buyer values the good more. The gains from trade are the difference of the two values if they trade, and burned money is not taken off.

*The answer.* No. However small a share one asks for, there is a joint distribution of the two values for which no such rule gets that share of the first best.

*What it means for prices and markets.* A buyer is tempted to name a lower value than the true one, and a seller a higher one. Burned money, such as a fee that goes to nobody, can be used to punish suspicious reports. The result says that this need not help. In our markets a false report by either side makes the gap between the two values look one step smaller. Smaller gaps are at least as common as larger ones. So money that is burned to punish false reports is burned at least as much after true ones. What helps against false reports is only that trade is given up. The traders themselves get no more than the gains from trade, so the same limit holds for what they keep.

*An example with invented figures.* A seller's value is a whole number of euros from $0$ to $199$, and a buyer's from $100$ to $299$. How likely a pair is depends only on the gap, the buyer's value less the seller's. Gaps above $100$ euros do not occur, all pairs with a gap of zero or less are equally likely, and larger gaps become rarer in the way given in the proof. For this market the proof shows that no rule gets more than $77.3$ percent of the possible gains. If the largest gap is $10000$ steps and not $100$, with as many more values, it is at most $58.1$ percent, and with a million steps $47.2$ percent. The limit goes to zero, but slowly.

*The exact theorem.* A rule gives for each pair of values $(s,b)$ the chance $x$ of trade, between $0$ and $1$, the mean payment $p_B$ of the buyer and the mean amount $p_S$ that the seller gets. It must satisfy

- $p_B\ge p_S$ for every pair of values;
- each buyer and each seller gets on average, given their own value, at least as much as by staying out;
- each buyer and each seller gets on average, given their own value, at least as much by the truth as by any other report.

For every $\varepsilon\gt0$ there is a joint distribution of finitely many values that are not negative, with positive first best, such that for every such rule

$$
E\left[(b-s)x(s,b)\right]\le\varepsilon E\left[\max(b-s,0)\right].
$$

*What it does not say.* The balance of payments is meant for every pair of values, as in the paper. The theorem is a worst case: for other correlated distributions burning money may help. The distribution depends on $\varepsilon$.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `no_constant_approximation`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/babaioff-nisan-shaulker-2026-wbb-bic-correlated-gft/Main.lean`. The rule, its conditions, the gains from trade and the first best are defined in the file.

*Known before.* The model, the table and the question are the work of the authors. That no constant share can be guaranteed without burning money (strong budget balance) is due to Rubinstein and Wang (2024). This is an unpublished manuscript, which we know only from papers that cite it. It may already cover money that is burned. Rubinstein, Tan and Zhou ([arXiv 2609.02872](https://arxiv.org/abs/2609.02872), 2026), one of whom is an author of the manuscript, cite it for the statement that "with correlations, even for the single bilateral trade problem no constant factor approximation is possible", and they do not say for which rules. We have not seen the manuscript and cannot tell. Babaioff, Nisan and Shaulker cite it for rules without burned money and still ask the question. For values that do not depend on each other a constant share is possible, as Deng, Mao, Sivan and Wang (2022) showed.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, which has only one version, at the one work found that cites it, at the works that cite an earlier paper on trade with correlated values by Dobzinski and Shaulker, at Crossref, OpenCitations and Zenodo, and at the web by subject. We found no earlier answer in the works we could read. The manuscript of Rubinstein and Wang, which may hold one, was not found. OpenAlex and the search of SSRN itself were not used. Of McAfee and Reny (1992), who show that correlation can also make full efficiency possible under conditions of their own, only the abstract was read. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
