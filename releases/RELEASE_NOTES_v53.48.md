# Release notes for Edition v53.48

Published: 26 December 2026, 13:35:19 UTC

## Summary

Edition v53.48 rebuilds the project's open-problem catalog into a structured, AI-ready master list across four tiers and streamlines the contribution guide so that open questions live in one place.

## What changed

- **New `OPEN_QUESTIONS.md` and rebuilt `docs/open-questions.html`:**
  - Prominent UTC generation timestamp (`26 December 2026, 13:35:19 UTC | Edition v53.48`) right under the heading.
  - Client-side tier filter buttons (`All`, `Tier 1`, `Tier 2`, `Tier 3`, `Tier 4`) and live text search on `docs/open-questions.html`.
  - **Tier 1 (8 items):** Grand open goals (unified predictive theory of error size and duration, real-market tests of the 23 main results, complete Lean 4 formalization, endogenous breakdown under trend-following, factor-of-two mispricing benchmark, arbitrage capital and mistake correlation measurements, life cycle of extreme mispricings, and upper bounds on hidden errors / learning across booms).
  - **Tier 2 (54 items):** 2 own-theory open problems plus 52 distinct major unsolved problems, partial proofs, holds, and Lean/Mathlib walls from the verified literature register (merging duplicate cards and excluding already-solved, dropped, or non-sharply-stated items).
  - **Tier 3 (30 items):** Verified public open, partial, or wall-documented literature problems retained from the checked pool, omitting dropped, duplicate, answered, unconfirmed-wording, and out-of-scope entries.
  - **Tier 4 (13 items):** Empirical testing, direct measurements, source checks, journal-version comparisons, ledger verification, and Lean formalization tasks, linking to `test-it.html`, `checked.html`, `disagreements.html`, and `take-part.html`.
  - Concise 5-step protocol for humans and AI agents picking up a problem.
- **Streamlined `docs/take-part.html` and `CONTRIBUTING.md`:**
  - Removed the duplicated list of twelve ready tasks (all consolidated into `OPEN_QUESTIONS.md` and `docs/open-questions.html` so nothing is lost).
  - Focused `take-part.html` on how to participate, how to check and verify results, how to submit contributions (GitHub Discussions, PR, issue, email), crediting/licence, and offering computing time, with short links to `open-questions.html` and `test-it.html`.
- **Site metadata and changelog:**
  - Bumped `<!--n:edition-->` to `v53.48` in `README.md` and `docs/index.html`, updated the top `Latest changes` item on `docs/index.html`, and added the v53.48 entry to `docs/history.html`.
  - Kept the exact v53.47 unified navigation bar and site footer (with Funding link).

## Checks run

- Verified zero em dashes (`\u2014`) in newly written `OPEN_QUESTIONS.md`, `docs/open-questions.html`, `docs/take-part.html`, `CONTRIBUTING.md`, and `releases/RELEASE_NOTES_v53.48.md`.
- Verified zero internal absolute local paths or private tokens/credentials.
- Verified zero broken internal `href` links across `docs/open-questions.html`, `docs/take-part.html`, `docs/index.html`, and `docs/history.html`.
- No independent human referee has examined the results.
