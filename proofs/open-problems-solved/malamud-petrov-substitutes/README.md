# The more managers know, the less it pays to know

Is good information always worth less when more fund managers have it?

*Who asked.* Semyon Malamud and Evgeny Petrov, Portfolio Delegation and Market Efficiency, working paper of EPFL and the Swiss Finance Institute, 5 February 2014, page 13, after equation (20):

"Our extensive numerical tests indicate that $A \lt 0$. However, we do not know whether the inequality $A \lt 0$ always holds."

Here $A$ says how the gain from better information changes with the share of managers who have it: if the share is $m$, the gain is $mA+B$.

*The answer.* $A\lt 0$ holds for all values that the paper allows. The integrals in equation (20) are printed with their limits exchanged; the statement is about the integrals with the limits put right.

*What it means for prices and markets.* Investors give their money to managers and pay them by results, often with a bonus for good years. Such a contract could change what information is worth to a manager. If it became worth more the more others have it, there could be two kinds of market: one where all study and prices are close to the truth, and one where nobody does. The theorem rules this out for one common contract. When more managers know more, prices move closer to the truth, and there is less left to gain. So the share of well informed managers is fixed by what information costs, and there is only one such share (Theorem 2.2 of the authors, which had $A\lt 0$ as a condition).

*An example with invented figures.* An asset is worth $1$ or $-1$. A manager's signal has an error of spread $2$, and with costly study of spread $1$. The contract pays a share of the profit and a bonus above a mark. In suitable units the gain from study is $0.131$ to a manager if nobody else studies, and $0.056$ if all others do. The difference is $A$, about $-0.075$. If study costs $0.09$, about $55$ percent of the managers study: then the gain is just the cost. (In the letters below: $\theta=1$, $d\kappa=1$, $2a/d=1$, $(c-1)/\kappa=1/2$, $\sigma_U=2$, $\sigma_I=1$.)

*The exact theorem.* The asset pays $\theta$ or $-\theta$ with equal chance. A manager who earns the return $R$ is paid $b+aR+d\max(R-c,0)$, with $a,d\gt 0$ and $c\gt 1$, and can take positions up to a limit $\kappa\ge (c-1)/\theta$. Signals have normal errors, with spread $\sigma_I$ for informed and $\sigma_U\gt\sigma_I$ for other managers. Other orders are spread evenly over an interval. Prices are formed as in equations (5), (13) and (15) of the paper, and $A$ is defined by (20) with integrals from $-\theta$ to $\theta$. Then $A\lt 0$.

*The limits of the integrals.* The paper prints them from $\theta$ to $-\theta$. Read in that way, the prices would have negative probabilities, and $B$ would be negative, while the paper says that it is positive. Lean checks both sides of this: with the limits put right the probabilities sum to one and the gain is $mA+B$, and the expression as printed is equal to $-A$.

*What it does not say.* It treats one contract that is the same for all, as in the question. The later sections of the paper, with contracts that differ between investors, are not covered.

*Lean.* The file is [Main.lean](Main.lean), and the theorem to read is `MalamudPetrov.A_neg`. The limits are treated in `MalamudPetrov.gain_eq`, `MalamudPetrov.densities_integrate_to_one` and `MalamudPetrov.A_printed_eq`. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/malamud-petrov-substitutes/Main.lean`. Equations (13) to (15) are taken from the paper as definitions. The figures of the example were computed apart from Lean.

*Known before.* The model, the equations and the theorem that needs $A\lt 0$ are the work of the authors. They prove $A\lt 0$ for small $\sigma_I$ or small $\theta$ (Proposition 3.3).

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They read the copy of the paper at EPFL, and looked at six works that are listed as citing it, at arXiv, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. Not opened: the page of the paper on SSRN, which refused us, so a later version there cannot be ruled out. OpenAlex, Semantic Scholar and Google Scholar were not used.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
