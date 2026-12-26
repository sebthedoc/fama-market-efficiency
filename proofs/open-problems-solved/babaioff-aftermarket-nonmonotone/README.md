# An auction with resale puts the good in the right hands

Does a good reach the right owner when it can be resold after the auction?

*Who asked.* Moshe Babaioff, Nicole Immorlica, Yingkai Li and Brendan Lucier, Making Auctions Robust to Aftermarkets, [arXiv 2107.05853](https://arxiv.org/abs/2107.05853), version 2 of 16 November 2022, page 30, footnote 22 (also ITCS 2023):

"We conjecture that this assumption is unnecessary and that any BNE of the combined market is efficient, even without this assumption."

The assumption is that a buyer with a higher value never bids less in the auction. BNE stands for Bayesian Nash equilibrium, and the combined market is the auction together with the trade after it.

*The answer.* The conjecture is right. In every equilibrium the good ends with the buyer who values it more, except with probability zero. This holds for the auction in which the winner pays the own bid and for the one in which everybody pays the own bid.

*What it means for prices and markets.* Bonds, licences and houses are often sold on soon after an auction. That changes how people bid. Somebody may bid high only to sell on, or bid low to hide how much they want the good. So the winner need not be the one who values it most, and what becomes known after the auction shapes the later bargain. The theorem says that with two buyers whose values are drawn alike none of this leaves the good in the wrong hands. Whatever is made public, and however the later trade is run, as long as nobody can be forced to trade and nobody puts money in from outside, the good ends where it is worth most.

*An example with invented figures.* Two dealers bid for a bond. To each it is worth between $0$ and $100$ euros more than its price elsewhere, every amount being equally likely, and each knows only their own figure. Take a dealer with the figure $60$. Whatever the equilibrium, there is a bid that beats the other in $60$ percent of cases. The dealer can make this bid, keep the bond when it is won, and refuse every later trade. In equilibrium the dealer cannot do worse than that. Adding this up over both dealers and the seller gives $66.67$ euros on average, and that is all there is to share: the higher of the two figures is $66.67$ on average. So nothing can be lost, in the auction or after it.

*The exact theorem.* Two buyers have values drawn independently from the same distribution on $[0,H]$, which gives no single value a positive probability. They bid in an auction in which the highest bid wins and either the winner or everybody pays the own bid. Ties are broken by lot. Then signals about the auction are sent out, by any rule, and a second market follows, by any rule under which each buyer can always keep what they have and the payments between the buyers do not need money from outside. Bids and later actions may use chance. In every Bayesian Nash equilibrium the final welfare equals $\max(v_1,v_2)$ almost surely.

*What it does not say.* It is about two buyers with the same distribution. The paper asks also that every value in the range be possible; this is not needed here.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `babaioff_aftermarket_nonmonotone_efficient`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/babaioff-aftermarket-nonmonotone/Main.lean`. Lean asks that a buyer can keep what they have for each outcome of the lots drawn in the second market, while the paper asks it on average over them. Since shares of the good are allowed in Lean, the second case is covered by taking averages, and this step is on paper.

*Known before.* The model, the theorem for bids that rise with the value, and the conjecture are the work of the authors. Hafalir and Krishna (2008) treat resale at a price named by the winner, in equilibria in which bids rise with the value. We know their article only from summaries.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at the one work that OpenCitations lists as citing it, which is on another subject, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the text in the proceedings, the article of Hafalir and Krishna, and the lists of citing works in Semantic Scholar and OpenAlex. Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
