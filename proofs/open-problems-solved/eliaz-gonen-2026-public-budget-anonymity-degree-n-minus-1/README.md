# Two bidders with public budgets: an efficient auction in which no lie is safe

With public budgets, can an auction be efficient and fair if a safe lie needs full knowledge of the other bids?

*Who asked.* Latif Eliaz and Rica Gonen, One Agent Short of Truthful: Near-Optimal Multi-Minded Combinatorial Auctions Beyond VCG, [arXiv 2612.35962](https://arxiv.org/abs/2612.35962), version 1 of 21 December 2026, Section 9, as the third of the open problems:

"With public budgets, no truthful, individually rational and Pareto-optimal auction satisfies an anonymity condition"

Here the paper cites two works of Gonen and Lerner. It goes on:

"Does degree $n-1$ admit one?"

Several goods are sold at once, and each bidder may value any bundle differently. Nobody can pay more than a budget that all know. A truthful auction is one in which a lie never helps, whatever the others report. For this setting Gonen and Lerner showed that such an auction cannot also be individually rational, Pareto optimal and anonymous in their sense. The degree measures how close an auction comes to being truthful. A lie is safe if it can help and can never hurt, given what the bidder knows of the other reports. Degree $n-1$ means that only a bidder who knows the reports of all $n-1$ others can have a safe lie.

*The answer.* We give a part: yes for two bidders, any number of goods and any positive public budgets, if every kind of auction is allowed. Three limits belong to this. There are only two bidders. The auction is not a menu mechanism in the sense of the paper: in one exceptional case the price of a bidder depends on a code of the bidder's own report. And it is Pareto optimal against all outcomes in which no bidder is paid, which is the definition of Gonen and Lerner; if payments to bidders were allowed, it would not be.

*What it means for prices and markets.* In sales of licenses or spectrum the bidders have budgets, and full truthfulness then has a price in efficiency or in equal treatment. The result says that this conflict comes from asking that no lie ever helps. If one asks only that no lie is safe for somebody who does not know the other bid, the conflict disappears for two bidders, at least on paper. The auction that shows it is not meant for use. Its exceptional price works like a trap for a liar. The paper reports that rules which read single digits of the reports have been called unnatural, and ours is of that kind.

*An example with invented figures.* Two goods, a store and a garage, are sold to two firms with budgets of $8$ and $9$ thousand euros. In thousands of euros the first values the store at $3$, the garage at $5$ and both at $8$. The second values them at $10$, $3$ and $22$. Values are first cut at the budget. Then the best split gives the garage to the first firm and the store to the second, $5+9=14$. Each pays what its presence costs the other in cut values: the first pays $9-9=0$, the second $8-5=3$. Now let the first firm think of a lie. Every possible report has a secret small number of its own. If the second firm happens to want only both goods together, at just the number that belongs to the lie, the first firm has to pay its full reported value, cut at the budget, instead of that small number. It cannot rule this out, so the lie is not safe.

*The exact theorem.* There are two bidders with the budgets $B_1,B_2\gt0$ and $m\ge1$ goods. A report gives a value to each bundle, zero to the empty one, and never less to a larger bundle. There is a deterministic auction with these properties, for all reports:

- the bundles do not overlap, and each price is at least $0$ and at most the budget and the reported value of the bundle won;
- no other outcome with prices between $0$ and the budgets is at least as good for both bidders and for the revenue and better for one of the three;
- if a bidder wins all goods, the lower one of value and budget for all goods is at least as high for this bidder as for the other. This is the anonymity condition of Gonen and Lerner (nonarbitrary hoarding);
- for every true value and every other report, there is a report of the other bidder for which the lie is strictly worse, or the lie never helps; and some lie helps for some report of the other. So the degree is exactly $1=n-1$.

*What it does not say.* Whether a menu mechanism can do the same stays open, and so do three or more bidders. We do not call the auction practical. The code exists because there are as many reports as real numbers; the theorem says nothing about computing it. A second paper of Gonen and Lerner, which the question also cites, was not read in full, so "anonymous" is meant in the sense of their first paper (Games 4, 2013, Definition 9).

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `degree_n_minus_one_with_public_budgets`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/eliaz-gonen-2026-public-budget-anonymity-degree-n-minus-1/Main.lean`.

*Known before.* The question and the setting are the work of Eliaz and Gonen, the impossibility and the definitions of Pareto optimality and anonymity that of Gonen and Lerner. The degree and prices that read digits of the reports are from Hartman, Segal-Halevi and Tao, [arXiv 2502.18805](https://arxiv.org/abs/2502.18805). To cut values at the budget and then charge what a bidder costs the other is due to Le (2014, 2018). The nearest earlier result is by Shinozaki (2023, and International Journal of Game Theory, 2025): an efficient rule for any number of bidders with budgets that is not obviously manipulable. That is a weaker demand on lies, and the rule does not have degree $1$.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the paper, which has only one version, at its references, at works that cite it or the papers named above in OpenCitations and Semantic Scholar, at Zenodo, at public code on GitHub and at the web by topic and authors. We found no earlier solution. Not opened: the full text of the second paper of Gonen and Lerner and the journal version of Shinozaki. OpenAlex was not asked.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
