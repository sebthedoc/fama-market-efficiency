# Edition v53.46: Call for Empirical Tests

Published 26 December 2026, 13:25:14 UTC (building on Edition v53.45, commit `27110dd`).

## What changed

- **New standalone page `docs/test-it.html` and markdown companion `EMPIRICAL_TESTS.md`:** Invites researchers with access to market data to test and try to refute the project's prepared predictions. Opens with an honest statement that the project concentrates on theory and Lean-checked proofs, and that no core theorem has yet passed a decisive test on market data.
- **Prepared prediction suites table:** Lists all nine working suites under `verification/predictions/` (`closing-speed`, `large-moves`, `trading-volume`, `gap-map`, `learning-machines`, `bubbles`, `ten-cases`, `lost-analysts`, `visible-bills`) with exact predictions, required data, refutation criteria, current status (explicitly marking already-refuted predictions such as `closing-speed`, ledger `V-00044: fail`), and GitHub links.
- **Frozen pre-search forecasts section:** Summarizes the 41 frozen forecast files (with addenda) under `verification/predictions/frozen/`, highlights representative open/untested forecasts for empirical researchers, and notes the three omitted sets described in `verification/predictions/README.md`.
- **Empirical Diagnostics and contribution channels:** Links to `docs/empirical.html` (Kalshi, Polymarket, SEC Form N-CSR mutual-fund returns) and mirrors `docs/take-part.html` contribution channels (GitHub Discussions, issues, pull requests, and `sebastian.sonntag@tuni.fi`), stating that both confirmations and refutations are published openly and credited by name if desired.
- **Cross-links across core pages:** Added concise one-sentence links to `test-it.html` / `EMPIRICAL_TESTS.md` in `README.md`, `docs/index.html`, `docs/our-results.html`, and `docs/take-part.html`.
- **Results page wording refinement:** Updated the opening sentence of `docs/our-results.html` (and `verification/build_result_subpages.py`) from "23 theorems on how wrong a market price can stay" to "the 23 main results proved in this project so far, on how wrong a market price can stay".
- **Edition bump:** Updated `<!--n:edition-->` in `README.md` and `docs/index.html` to `v53.46`, updated the top entry in Latest changes on `docs/index.html`, and added `v53.46` to `docs/history.html`.

## Verification

- Zero em dashes in all newly written text.
- Zero broken internal `href` links across `docs/test-it.html`, `docs/index.html`, `docs/our-results.html`, `docs/take-part.html`, and `docs/history.html`.
- Clean `git status` and `git diff --stat` with no temporary files or stray changes.

All proofs were found, written, and read by AI systems; no independent human referee has examined them. No core theorem has yet passed a decisive test on market data, and one empirical prediction (`closing-speed`, Result 8) was tested and refuted.
