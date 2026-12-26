# Which questions need the most tests when one has to answer

Which questions need the most noisy tests if one has to answer?

*Who asked.* Matvey Soloviev and Joseph Y. Halpern, Information Acquisition Under Resource Limitations in a Noisy Environment, *Journal of the ACM* 69(3), article 20, 2022. The words are those of the authors' copy of July 2022, Section 6, last paragraph; [arXiv 2005.10383](https://arxiv.org/abs/2005.10383), version 1, page 14, has the same:

"The definition of test complexity makes sense in the alternative setting as well, though the values it takes change; we conjecture that the theorem about XOR being hardest can be adapted with few changes."

XOR of $n$ facts is true if an odd number of them hold. In the alternative setting the agent may no longer stay silent and has to guess.

*The answer.* It can be adapted. The paper gives no formula for the adapted theorem, so the wording is ours: we take away the option to stay silent and leave the definition of test complexity and the theorem as they stand. We say nothing about whether the changes are few.

*What it means for prices and markets.* This goes with the other question of these authors on this page, about people who may stay silent. A trader who holds a position, or a judge who has to rule, cannot stay silent. How many checks of the facts does it take before the answer is worth more than nothing on average? The theorem says that the worst case is the same as before: a question in which every single fact can turn the answer around. One thing does change. For those who may stay silent this is the only worst case. For those who must answer, others can be as bad.

*An example with invented figures.* There are two facts, each true with chance one half, and a check is always right. A right answer gains $2$ and a wrong one costs $7$. For the question whether exactly one of the two holds, the best plan yields $-2.50$ on average with no check, the same with one check, and $2$ with two. For the question whether both hold, it yields $-0.25$ with no check, the same with one check, and $2$ with two. Both questions need two checks.

*The exact theorem.* All $2^n$ cases of $n$ facts are equally likely. A test of fact $i$ is right with probability $1/2+\alpha_i$, where $0\le\alpha_i\le 1/2$, independently of other tests. A strategy with $k$ tests picks each test by the outcomes so far and then says true or false. A right answer pays $g\gt 0$, a wrong one $b\lt 0$. The test complexity of a formula is the least $k$ for which some strategy has a positive expected payoff, and infinite if there is none. No formula has a greater test complexity than the XOR of all $n$ facts, and the negation of XOR has the same.

*What it does not say.* The cases must be equally likely. If the test of one fact is a mere coin toss and $g+b\le 0$, the test complexity of XOR is infinite, and the statement has no content.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `xor_hardest`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/xor-hardest-forced-guess/Main.lean`. That the number is finite when all $\alpha_i\gt 0$ is on paper only. The figures of the example were computed apart from Lean, in exact fractions.

*Known before.* The model, and the theorem for agents who may stay silent, are the work of the authors. The way in which our proof handles the noise is a standard tool in the study of Boolean functions. Evans and Pippenger (1998) and others give lower bounds for the number of noisy tests that XOR needs; as far as their abstracts show, they do not compare it with every other formula.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at arXiv, at the copy on Halpern's page, at works that cite the article, at Zenodo, at work on noisy decision trees, and at the web by title, authors and topic. We found no earlier solution. Not opened: the page of the journal, Soloviev's thesis of 2021 (Cornell), and the full text of the older articles. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
