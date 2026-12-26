# Edition v53.47: Enriched Deep Result Pages, Funding Statement, and Unified Navigation

Published 26 December 2026, 13:30:59 UTC (building on Edition v53.46, commit `989bdc6`).

## What changed

- **23 enriched standalone result pages under `docs/results/`:** Replaced all 23 theorem subpages across Themes 1 to 4 with the enriched deep-dive versions (adding deeper derivations, worked details, and visual context while preserving all MathML formulas, proof references, ledger records, and caveats).
- **New `docs/funding.html` (Funding and Competing Interests):** Records salary (Tampere University only), project costs (approximately half Tampere University and half personally funded by Sebastian Sonntag), external funding (none), competing interests (none), and the update policy with the publication UTC timestamp. Linked from `docs/about.html`, `README.md`, and the footer of `docs/index.html`, `docs/our-results.html`, `docs/about.html`, `docs/funding.html`, `docs/test-it.html`, and `docs/take-part.html`.
- **Unified top navigation bar across all HTML pages under `docs/`:** Standardized the `<nav class="nav">` menu across top-level `docs/*.html`, `docs/results/*.html`, `docs/solved/*.html`, and `docs/chapters/*.html` with exact relative prefixes and active states. Every page now exposes: Overview, Results, Open problems solved, Disagreements, The monograph, Empirical tests, Open questions, How it is checked, Swarm, Open science, Releases, Take part, About, and Funding.
- **Edition bump:** Updated `<!--n:edition-->` in `README.md` and `docs/index.html` to `v53.47`, updated the top entry of Latest changes in `docs/index.html`, and added `v53.47` to `docs/history.html`.

## Verification

- All 23 files under `docs/results/` present with 263 or more total `<math>` elements.
- Every inline `<svg>` across all 23 `docs/results/*.html` files parses cleanly with `xml.etree.ElementTree.fromstring`.
- Zero em dashes in `docs/funding.html`, `releases/RELEASE_NOTES_v53.47.md`, and all 23 `docs/results/*.html` files.
- Zero broken internal `href` links across all updated HTML files under `docs/`.
- Clean `git status` and `git diff --stat` with no temporary files or stray changes.

All proofs were found, written, and read by AI systems; no independent human referee has examined them. No core theorem has yet passed a decisive test on market data.
