# Only one kind of question needs the most tests

Which questions need the most noisy tests before a guess pays?

*Who asked.* Matvey Soloviev and Joseph Y. Halpern, Information Acquisition Under Resource Limitations in a Noisy Environment, *Journal of the ACM* 69(3), article 20, 2022. The words are those of the authors' copy of July 2022, page 20, after Theorem 5.2; [arXiv 2005.10383](https://arxiv.org/abs/2005.10383), version 1, page 12, has the same:

"Theorem 5.2 does not rule out the possibility that there are formulae other than those equivalent to the $n$-variable XOR or its negation that maximise test complexity. We conjecture that this is not the case except when $q = 0$; this conjecture is supported by experiments we've done with formulas that have fewer than eight variables."

XOR of $n$ facts is true if an odd number of them hold.

*The answer.* The conjecture is right whenever every test carries some information.

*What it means for prices and markets.* An analyst has to judge a statement that depends on several facts, such as "the merger pays if the plant is sound or the patent holds". Each fact can be checked, but every check may err, and each costs time. A right judgment pays, a wrong one costs more, and one may stay silent. How many checks are needed before speaking up can pay? The authors showed that the most are needed when every fact always matters: whatever the others are, a change in one turns the answer around. The theorem says that this is the only such case. As soon as one fact does not matter in some situation, fewer checks are enough. So statements in which facts back each other up are cheaper to act on than those in which each can upset the whole.

*An example with invented figures.* These are the figures of the authors' Example 5.3. There are two facts, each true with chance one half, and a check is right three times in four. A right judgment gains $1$, a wrong one costs $16$, and silence costs nothing. To judge "the first or the second holds" two checks can be enough, both of the same fact and both good. To judge "the first holds" takes three. To judge "exactly one of the two holds" takes seven. With fewer checks than that it is better to stay silent, whatever they show.

*The exact theorem.* All $2^n$ cases of $n$ facts are equally likely. A test of fact $i$ is right with probability $1/2+\alpha_i$, where $0\lt\alpha_i\le 1/2$, independently of other tests. A strategy with $k$ tests picks each test by the outcomes so far and then says true, says false, or stays silent. A right answer pays $g\gt 0$, a wrong one $b\lt 0$ with $g+b\le 0$, and silence $0$. The test complexity of a formula is the least $k$ for which some strategy has a positive expected payoff. It exists for every formula, and it is greatest exactly for the formulas equivalent to the XOR of all $n$ facts or its negation.

*What it does not say.* The condition $\alpha_i\gt 0$ is needed. If the test of one fact is a mere coin toss, no number of tests is enough for XOR, nor for that fact alone, and the two tie in this sense. The authors do not discuss this case. They leave out $q=0$, which means $g=-b$; with their Definition 5.1 our theorem holds there as well. Cases that are not equally likely are not covered.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `maximal_iff_xor` and `enough_nonempty`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/xor-test-complexity/Main.lean`. The figures of the example were computed apart from Lean, in exact fractions.

*Known before.* The model and the theorem that XOR needs the most tests are the work of the authors. The way in which our proof removes the noise is a standard tool in the study of Boolean functions.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at arXiv, at the copy on Halpern's page, at works that cite the article, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the page of the journal, and Soloviev's thesis of 2021 (Cornell); the authors' copy of July 2022 still prints the conjecture. OpenAlex and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
