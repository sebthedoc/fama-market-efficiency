# Edition v53.45: Results overview redesign and 23 standalone theorem subpages

Published 26 December 2026, 13:14:29 UTC (building on Edition v53.44, commit `fc45dad`).

## What changed

- **23 standalone theorem subpages under `docs/results/`:** Each main result (1 to 23) now has its own page (`docs/results/result-<N>-<slug>.html`) matching the layout, navigation, and CSS tokens of `docs/solved/*.html`. Every mathematical formula (all 263 MathML `<math>` elements inside the 23 results), proof reference, ledger ID, caveat, and exact wording is preserved verbatim from the canonical snapshot `verification/our_results_source.html`.
- **Rebuilt `docs/our-results.html` overview:** Groups all 23 results into four themes:
  1. Hidden errors and the cost of correction (Results 1, 2, 9, 11, 12)
  2. When correction fails or jumps (Results 3, 6, 8, 14, 21)
  3. Visible errors, bubbles and persistence (Results 4, 7, 13, 15, 16, 17, 20)
  4. Limits of testing, payoffs and markets (Results 5, 10, 18, 19, 22, 23)
- **Verification status summary bar:** Primary mutually exclusive count across all 23 results: 1 Lean checked in full (Result 4; Result 5 also has one arithmetic step in Lean), 15 ledger verified (Results 1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 19 first half, 23), 6 paper proof with no ledger record yet (Results 16, 17, 18, 20, 21, 22), and 1 empirical prediction refuted on data (Result 8; theorem proof also in ledger, `V-03239`).
- **Two inline SVG diagrams:** Result 1 (`V = 2k` linear slope 2 up to `k = V_0/2`) and Result 3 (abrupt breakdown jump from `V_L` to `V_0` as correction cost `k` drops through `V_L/2`). No external JS or CDN dependencies.
- **Reproducible generator:** Added standard-library Python script `verification/build_result_subpages.py` and canonical source snapshot `verification/our_results_source.html`.
- **Legacy anchor redirects:** Added a small inline JavaScript map on `docs/our-results.html` so legacy `#1-...` through `#23-...` links jump directly to the matching subpage under `docs/results/`.
- **Collapsible context sections:** Preserved *Words and letters* (all 10 MathML `<math>` elements), *What they say together*, *What failed*, and *What is not known* in `<details>` blocks, with concise links to `solved-problems.html` and `disagreements.html`.
- **Chapter cross-links:** Each subpage links to its monograph chapter and notes how many solved open problems belong to that chapter (from `chapter_links.json`).

## Verification

- All 23 results appear as both overview cards and standalone `docs/results/result-<N>-<slug>.html` files.
- MathML `<math>` count preserved identically: 263 across the 23 subpages plus 10 in *Words and letters* = 273 total, matching the original `docs/our-results.html`.
- Zero broken internal links across `docs/index.html`, `docs/our-results.html`, all 23 `docs/results/*.html` files, `docs/history.html`, `docs/solved-problems.html`, and `docs/disagreements.html`.
- Inline SVG XML well-formedness verified with `xml.etree.ElementTree.fromstring`.

All proofs were found, written, and read by AI systems; no independent human referee has examined them. No result on the Results page has passed a test on market data, and one empirical prediction (Result 8) was tested and refuted.
