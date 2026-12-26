# For two experts, honest reports cost less than was believed

For two experts, what does it cost to learn whom to trust and keep both honest?

*Who asked.* Junpei Komiyama, Nishant A. Mehta and Ali Mortazavi, No-Regret Incentive-Compatible Online Learning under Exact Truthfulness with Non-Myopic Experts, [arXiv 2502.11483](https://arxiv.org/abs/2502.11483), version 1 of 17 February 2025, pages 2 and 3 (also EC 2025):

"The $T^{2/3}$ appears (rather than $\sqrt{T}$) because our mechanism is exploration-separated; we believe that this dependence on $T$ is unimprovable for any truthful mechanism."

On page 11 they add: "It is unclear if this price is avoidable here." The regret is how much worse one does over $T$ rounds than with the better expert from the start.

*The answer, for two experts.* It can be improved. There is a truthful rule for two experts whose regret is at most $\sqrt{T}(\ln(1+3\sqrt{T})+2)$. Since the sentence speaks of any truthful mechanism, this refutes it as it stands. Nothing is shown for three or more experts.

*What it means for prices and markets.* A fund follows one of two analysts in each period and sees only the forecast it follows. The analysts want to be followed, now and later, so they may shade what they say. A rule is truthful if honest forecasts give each of them the best chance to be picked in every later period. The authors had such a rule, but it keeps the periods in which it learns apart from those in which it uses what it knows, and this costs a loss of order $T^{2/3}$. The theorem says that with two analysts this separation is not needed.

*An example with invented figures.* Over $1000$ rounds one expert is always right and the other always wrong, and nobody knows which is which. Our rule keeps a score that starts at zero and picks the first expert with a chance that rises with the score. When the picked expert is wrong, the score moves against them, but only by a further draw, whose chance is set so that the rarely picked expert is not judged more often than the other. On average the rule follows the wrong expert in $107$ of the $1000$ rounds. The bound of the theorem is $207.5$.

*The exact theorem.* There are two experts, and losses lie in $[0,1]$. Let $\eta=1/\sqrt{T}$, and start with $d=0$. In each round pick expert $1$ with chance $p_1=1/(1+e^{-\eta d})$ and expert $2$ with chance $p_2=1-p_1$. If expert $i$ is picked and has loss $l$, then with chance $l\min(p_1,p_2)/p_i$ move $d$ by one, down for expert $1$ and up for expert $2$. Then:

- the rule is truthful in the exact sense of the paper (Definition 6), for both experts, at every state and for every later round, when the losses come from a strictly proper scoring rule;
- against every sequence of losses fixed in advance, the expected loss is at most that of the better expert plus $\sqrt{T}(\ln(1+3\sqrt{T})+2)$.

*What it does not say.* The same rule does not carry over to three experts: in our simulations its regret then grows faster than $T^{2/3}$. The other conjecture of the authors (Section 6), for the case that all reports are seen, is another question. As in the paper, an expert's beliefs about different rounds are independent of each other.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `komiyama_bandit_regret_sqrt_T_N2`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/komiyama-bandit-regret-rate/Main.lean`. In Lean the beliefs of the experts have finitely many outcomes. For other beliefs the same argument works on paper, since only the mean loss of the other expert matters. The figures of the example were computed apart from Lean.

*Known before.* The question, the notion of truthfulness and a rule with regret of order $T^{2/3}$, up to a logarithm, for any number of experts are the work of the authors. Regret of order $\sqrt{T}$ without the demand of truthfulness is classical. Zimmert and Marinov (2024) reach it with a rule that is truthful only for experts who look no further than the next round.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at arXiv (there is one version), at the later papers of the three authors, at the citation record of the article, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
