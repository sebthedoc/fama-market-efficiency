# Two classes of debts are enough for a stable way of paying

Do banks need long lists of priorities to reach a stable way of paying each other?

*Who asked.* Martin Hoefer and Lisa Wilhelmi, Seniorities and Minimal Clearing in Financial Network Games, [arXiv 2205.15628](https://arxiv.org/abs/2205.15628), version 1 of 31 May 2022, page 12, Section 3.2 (published at SAGT 2022):

"Note that each improvement step adds one vector of thresholds to the strategy of every player. In contrast, for max-clearing games the strong equilibrium can be obtained using only a single set of thresholds for each player. It is an interesting open problem if a similar property can be shown for min-clearing games with reduction consistent strategies."

A threshold says how much of a debt is paid in the first class; the rest of it comes in the second. In min-clearing, payments start from nothing and grow only as money arrives. In a strong equilibrium no group of banks can change how it pays so that each of the group ends up with more.

*The answer.* Yes: every network has a strong equilibrium under min-clearing with one vector of thresholds for each bank. Reduction consistency, a condition on how payments are split, is not needed. We read "can be obtained" as "exists", as the authors use it for max-clearing. Whether single steps of improvement with one vector lead there from every start is not answered.

*What it means for prices and markets.* A bank in distress may have some choice in whom to pay first, and paying the right one can bring money back in a circle. If many banks do so, the outcome could need long lists of priorities, or never come to rest. The theorem says that a simple rule is always enough. For each debt a bank names one amount that comes first; all first amounts are then paid in full, and nobody, alone or in a group, has reason to change. How the money is shared within each class makes no difference to this.

*An example with invented figures.* Bank A has $1$ million. It owes $2$ million to B and $2$ million to C, and B owes $2$ million to A. If A pays C first, C gets $1$ million, nothing comes back, and A has had $1$ million in all. If A puts its debt to B in the first class, the money goes round: B passes on to A what it gets, until the debts between A and B are settled, and A still has $1$ million for C. Now A has had $3$ million in all, B $2$ and C $1$. This is stable, and A needs only two classes.

*The exact theorem.* There are finitely many banks. Bank $v$ has assets $b_v\ge 0$ from outside, and each debt $e$ has a size $c_e\gt 0$. A strategy says, for each amount that a bank may have, how much goes to each debt; it never falls in the amount, and all money is spent until all debts are paid. The outcome is the least flow of payments that fits all strategies, and a bank wants to have as much as possible. For every network there are thresholds $t_e$ with $0\le t_e\le c_e$ such that the following is a strong equilibrium, in whatever way the banks share the money within a class: each bank first pays its debts up to $t_e$, and then the rest. Groups may depart to any strategies, not only to those with thresholds.

*What it does not say.* Nothing is said about how fast such thresholds can be found, nor about the further question of the paper on improvement steps without reduction consistency.

*Lean.* The file is [Main.lean](Main.lean), and the theorems to read are `single_threshold` and `exists_clearing`, which says that the least flow exists. Lean 4.36.0 with Mathlib accepts it (26 December 2026). It has no gap (no `sorry`) and no axiom of its own: Lean names only propext, Classical.choice and Quot.sound. To run it, in the folder `proofs/lean`: `lake exe cache get`, then `lake env lean ../open-problems-solved/hoefer-wilhelmi-single-threshold/Main.lean`. The figures of the example were computed apart from Lean.

*Known before.* The model and the strong equilibria with many vectors of thresholds (Theorem 11) are the work of the authors, and the last step of our proof follows the idea of their Lemma 10.

*How we searched.* Two searches were made on 26 December 2026, the second by an AI session that had no part in the solution. They looked at arXiv, at 13 works that cite the paper (by title, five of them opened), at later papers of the authors, at Zenodo, and at the web by title, authors and topic. We found no earlier solution. The text of the proceedings was not opened.

*The proof.* It is written out for people in [PROOF.md](PROOF.md). An AI session that had no part in the solution held the formal statement against the printed words. No human referee has examined it.

The page [Open problems solved](../../../OPEN_PROBLEMS_SOLVED.md) holds this and the other problems. `make verify-open-problems`, in the main folder, runs Lean on all of them. If you know an earlier solution or find an error, please [tell us](https://github.com/sebthedoc/the-price-of-being-right/issues).
