# Edition v53.44: Dindo and Massari (2020) solved, monograph chapter links, and solved-problems table layout

Published 26 December 2026, 13:01:26 UTC (building on Edition v53.43, commit `935a81d`).

## New open problem solved in v53.44 (checked by Lean)

- **Problem 195:** *Risk-neutral wisdom of the crowd fails under low CRRA risk aversion* (Dindo and Massari, *Theoretical Economics* 15(4), November 2020, pages 1627 to 1668, Section 4.2, page 1643; DOI `10.3982/TE3924`). Answered in the negative: in an explicit two-state, three-agent economy satisfying all hypotheses A1 to A5 with identical CRRA risk aversion $\gamma = 1/100$, constant endowments, and discount factor $\beta = 1/10$, the risk-neutral price stays bounded away from the true probability in every competitive equilibrium as $\bar{\alpha} \to 0$. Formalized with zero hypotheses in `proofs/open-problems-solved/dindo-massari-2020-wocrn-low-rra/Main.lean` (`DindoMassariLowRRA.dindoMassari_2020_full_result` and `DindoMassariLowRRA.ceEconomy_example_nonvacuous`, zero `sorry`, zero `native_decide`, standard axioms only).

## Editorial and site updates

- Updated the Open problems solved summary in `README.md`, `RESULTS.md`, `OPEN_PROBLEMS_SOLVED.md`, and `docs/our-results.html` with approved em-dash-free wording and updated counts.
- Added monograph chapter links (`Related to Chapter X`) to 182 of 184 problem subpages under `docs/solved/` (cleanly skipping the 2 unmapped problems: `delegation-games` and `ado-jury-order`), plus a compact `Chapter` column in `docs/solved-problems.html`.
- Fixed desktop table layout on `docs/solved-problems.html` (`table-layout: fixed; width: 100%`) with balanced column widths (Problem 34%, Authors 14%, Answer 29%, Chapter 8%, Status 8%, Lean 7%), tightened vertical padding, flush filter bar, and mobile stacking.
- Regenerated `docs/solved-problems.html`, all 184 `docs/solved/*.html` subpages, and `docs/disagreements.html`.

## Counts

- Total open problems published: **184** (144 in full, 38 in part, 2 answered earlier by others and excluded from the count).

All proofs were found, written, and read by AI systems; no independent human referee has examined them. Lean has checked the formal theorems listed in `proofs/open-problems-solved/problems.json`.
