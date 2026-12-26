# Risk-neutral wisdom of the crowd under low CRRA risk aversion

Does naive consensus learning from risk-neutral prices still produce accurate markets when surviving agents have low CRRA risk aversion (below 1)?

*Who asked.* Pietro Dindo and Filippo Massari, *The wisdom of the crowd in dynamic economies*, *Theoretical Economics* 15(4), November 2020, pages 1627 to 1668 ([10.3982/TE3924](https://doi.org/10.3982/TE3924)), Section 4.2, page 1643 (PDF page 17). Section 4.3 (page 1644) refers back to the same restriction for Theorem 2:

"Proposition 6 tells us that, with general preferences, $p^{RN}$ might be less accurate than $p^M$ or even $\pi^{BIP}$ in equilibrium. This eventuality makes it harder for the WOCRN to occur when agents rely on $p^{RN}$ rather than $p^M$. Stronger conditions are needed to prevent the system from entering a dynamics that has long-run heterogeneity but does not deliver an accurate consensus and our proof technique cannot handle this case. In this paper, we focus on the case in which all agents in $\bar{I}$ have CRRA utility with $\gamma^i > 1$ and leave the general case for future research."

*The answer.* No. Theorem 2 does not hold for all CRRA risk aversion values in $(0, 1)$. We construct an explicit counterexample inside all hypotheses A1 to A5 of Theorem 2 with two states, three agents (all in $\bar{I}$), identical CRRA risk aversion $\gamma = 1/100$, constant endowments, and common discount factor $\beta = 1/10$, where the risk-neutral price remains bounded away from the true probability in every competitive equilibrium as $\bar{\alpha} \to 0$.

*Lean.* The entry file is [Main.lean](Main.lean), importing `Statement.lean`, `Dynamics.lean`, `Equilibrium.lean`, `Existence.lean`, `Probability.lean`, `MainCore.lean`, `Bridge.lean`, and `Certificate.lean`. The theorems to read are `DindoMassariLowRRA.dindoMassari_2020_full_result` and `DindoMassariLowRRA.ceEconomy_example_nonvacuous`. It has no `sorry`, no `native_decide`, and uses only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

*How we searched.* Checked on 26 December 2026 across OpenAlex (`W2761102845`, 28 of 29 citing works scanned), Semantic Scholar (27 of 27 citing works scanned), Crossref (23 citations), Zenodo API, DataCite API (including `client_id:` queries and all 15 frequent depositors), and Dindo and Massari's 2025 working paper *Learning Models from Prices*. No earlier resolution was found.

*The proof.* See [PROOF.md](PROOF.md). No independent human referee has examined it.
