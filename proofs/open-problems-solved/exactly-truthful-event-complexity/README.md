# An honest contest of forecasters with fewer events

How many events does an honest contest of forecasters need?

*Who asked.* Rafael Frongillo, Robert Gomez, Anish Thilagar and Bo Waggoner, Efficient Competitions and Online Learning with Strategic Forecasters, [arXiv 2102.08358](https://arxiv.org/abs/2102.08358), version 2 of 10 June 2021, Section 7, page 17 (also at the conference EC 2021):

"An interesting open question remains as to what happens in the gap between these two bounds. Are there exactly truthful mechanisms with optimal event complexity?"

Many forecasters give chances for the same events, and one winner is chosen. A rule is exactly truthful if each forecaster has a strictly higher chance to win by saying what they believe than by saying anything else. The event complexity is the number of events after which the winner is almost surely nearly the best. The two bounds are $n\log n$ for the exactly truthful rule ELF with $n$ forecasters, and $\log n$ for a rule that is only approximately truthful. No rule can do better than order $\log n$.

*The answer.* The question itself, whether an exactly truthful rule can reach the order $\log n$, stays open. We show that $n\log n$ is not the limit: a knockout contest is exactly truthful and needs order $n$.

*What it means for prices and markets.* Funds, firms and prize contests pick one forecaster by past results. If the best score wins, it pays to exaggerate: a bold forecast loses more often but wins big when it comes true. A rule that takes this temptation away needs more events before the choice can be trusted. The theorem says that this price of honesty grows with the number of forecasters more slowly than was known. It is a statement about very large numbers. In a contest of real size the bound we prove is above the one known for ELF, so nobody should change their rule because of it.

*An example with invented figures.* Two forecasters meet in a match over one event, rain tomorrow. One says $0.80$, the other $0.50$. A forecast of $r$ scores $1-(1-r)^2$ if it rains and $1-r^2$ if not. The point goes to the first with chance $1/2$ plus a quarter of the difference in scores: $0.5525$ if it rains and $0.4025$ if not. If the first really believes in $0.80$, they expect the point with chance $0.5225$. By saying $0.95$ they would expect it with chance about $0.5169$. So the exaggeration does not pay. With many events the match goes to whoever has more points.

*The exact theorem.* For every number of forecasters $n\ge 2$ there is a rule with these properties.

- For all reports of the others and every belief in independent events, a forecaster's chance to win is strictly higher with the true belief than with any other report.
- Let accuracy be $1$ minus the mean squared distance between the forecasts and the true chances. For $0\lt\varepsilon\le 1$ and $0\lt\delta\lt 1$, if all report what they believe and the number of events is at least

$$
\frac{26000n(1+\ln(1/\delta))}{\varepsilon^2},
$$

then with probability at least $1-\delta$ the winner's accuracy is within $\varepsilon$ of the best.

The rule does not depend on $\varepsilon$ or $\delta$. The forecasters play a knockout contest, and each event is given at random to one match or to none.

*What it does not say.* The bound known for ELF is $5(n-1)\ln(4(n-1)/\delta)/\varepsilon^2$. Ours is smaller only when $\ln n$ is above about $5000$, and for $\delta=0.1$ only above about $17170$. Our constant was not made as small as it could be. A knockout contest cannot go below order $n$ in this way, since matches that touch each other must use different events and there are $n-1$ matches.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `linear_events`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/exactly-truthful-event-complexity/Main.lean`.

*Known before.* The question, the notion of event complexity and the bounds for ELF are the work of the authors. ELF itself is by Witkowski, Freeman, Vaughan, Pennock and Krause (2018), and a match of our contest between two forecasters is close to it. Contests in rounds with a shrinking allowance for error are known from the search for the best of several options when nobody acts strategically (Even-Dar, Mannor and Mansour, 2002 and 2006). Komiyama, Mehta and Mortazavi ([arXiv 2502.11483](https://arxiv.org/abs/2502.11483)) study exactly truthful learning over time; their bound does not give order $n$ here.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at the versions of the paper, at the $16$ works that OpenCitations lists as citing it, at Zenodo, and at work on contests of forecasters and on the search for the best option. We found no earlier solution. The printed article of the conference was not opened. OpenAlex and Semantic Scholar gave no answers on that day, and Google Scholar was not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
