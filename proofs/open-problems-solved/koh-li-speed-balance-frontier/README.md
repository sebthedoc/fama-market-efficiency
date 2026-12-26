# Simple bad news does not give every best trade-off

Is news that only reveals bad products the best there is?

*Who asked.* Andrew Koh and Ricky Li, Balanced Social Learning, [arXiv 2610.25814](https://arxiv.org/abs/2610.25814), version 1 of 19 October 2026, page 25, footnote 30:

"We conjecture that every point on the speed–balance frontier can be achieved with binary bad news experiments, i.e., that varying $p \gt 0$ traces out the frontier."

*The answer.* The conjecture is false. In one example a kind of news with three signals does better than all binary bad news in both respects at once. The paper draws the frontier in its Figure 6 and does not define it. We read it as the pairs of speed and balance that no other pair beats.

*What it means for prices and markets.* Buyers who choose one after the other between two new products learn from what earlier buyers report. Two things matter. The first is how soon they choose well. The second is how likely it is that they choose well in the long run, since a good product can be dropped for ever after a slow start. Binary bad news means that a bad product is found out with a fixed chance $p$ at each try, and a good one never. A larger $p$ is faster and more risky. The conjecture says that nobody who designs reviews needs anything else. The example shows that it can pay to let good reports differ in strength as well.

*An example with invented figures.* This is the example of the proof. Each of two products is good with chance $0.3$. A good product gives a mild good report with chance $0.3$ and a strong one with chance $0.7$. A bad product gives the mild one with chance $0.12$, the strong one with chance $0.007$, and otherwise a bad report. After one mild report a buyer thinks the product good with chance $0.517$, after a strong one with chance $0.977$. In the long run the buyers choose right with chance $0.9144$, and the measure of speed is $0.8332$. Binary bad news with $p=0.77$ comes to $0.9140$ and $0.8287$, and with $p=0.80$ to $0.9125$ and $0.8305$. Both are behind in both respects.

*The exact theorem.* There are two actions, each of high value with chance $3/10$, independently. The private tastes of each person are uniform on the square from $0$ to $1/2$, everybody sees the whole record, and the discount factor is $\delta=1/4$. Let $V$ be the probability that the loss from wrong choices goes to zero, and $S$ the discounted share of right choices, as in the paper. Let $\phi$ be the experiment of the example. Then for no $p$ from $0$ to $1$ does binary bad news $\phi^p$ have both

$$
V(\phi^p)\ge V(\phi)-\frac{1}{100000}\quad\text{and}\quad S(\phi^p)\ge S(\phi)-\frac{1}{100000}.
$$

So there is a point on the frontier that binary bad news does not reach, not even in the limit. The same holds if speed is measured by the rate of Definition 2 of the paper.

*What it does not say.* This is one example with one discount factor. An exact calculation outside Lean gives the same for $\delta=1/2$. Whether the conjecture holds in other cases, or for $\delta$ near $1$, is not decided. The theorems of the paper are not touched. Which kinds of news do give the whole frontier is open.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `no_binary_bad_news_reaches`, `frontier_not_traced` and `no_binary_bad_news_reaches_KL`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/koh-li-speed-balance-frontier/Main.lean`. The run takes several minutes and about 11 GB of memory. In `frontier_not_traced` the frontier is that of experiments with three signals. For experiments of every kind the same argument works on paper.

*Known before.* The model, the two measures, the theorems on bad news and the conjecture are the work of Koh and Li.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at the one work that Semantic Scholar lists as citing it (by title), at Zenodo, and at the web by title, authors and topic. We found no earlier solution. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
