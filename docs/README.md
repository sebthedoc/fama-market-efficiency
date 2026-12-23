# The Price of Being Right

**From Hypothesis to Quantitative Theory: The Limits of Market Efficiency**

For more than fifty years, financial economics has rested on two foundational pillars: Fama's (1970) Efficient Market Hypothesis and Grossman and Stiglitz's (1980) landmark theorem on the paradox of costly information. Together, they established both *why* markets tend toward efficiency and *why* perfection is fundamentally impossible. Yet neither gave a quantitative theory of where the boundary actually lies.

*The Price of Being Right* builds directly on both foundations to develop a **unified, quantitative theory** of the limits of market efficiency, presented as an open **578-page monograph** (157 unique references), supported by **53 core Lean 4 modules** (31,893 lines, 1,914 syntactic `theorem`/`lemma` declarations, 1,897 active; 4,570 kernel theorem constants across 71 built targets, plus `FV1993.lean` in v32.0, zero `sorry`; `lake build` emits 186 Mathlib module-system advisory hints: `consider adding module`) covering algebraic and finite-state cores with continuous-time stochastic premises taken as explicit hypotheses, outward-rounded interval arithmetic, and evidence summaries from three real-world market settings alongside 120 listed studies (110 distinct DOIs, author-coded and unblinded).

> **Download Monograph PDF (v32.0, 578 pp.):** [`./the-price-of-being-right-v32.0.pdf`](./the-price-of-being-right-v32.0.pdf)
>
> **Zenodo DOI:** [`10.5281/zenodo.25565265`](https://doi.org/10.5281/zenodo.25565265)
>
> **arXiv Preprint:** Pending moderation (`arXiv:submit/8552841`, 575 pp. build); the public arXiv identifier and link will be added here upon posting.

> **Call for Community Review:** This is an open research project with **zero external human peer-referee reports so far** (`[human-ref] = 0`). Mathematicians, financial economists, econometricians, and Lean 4 specialists are warmly invited to inspect the proofs, challenge the assumptions, reproduce the checks, and report errors or counterexamples via [GitHub Issues](https://github.com/sebthedoc/the-price-of-being-right/issues) or at `sebastian.sonntag@tuni.fi`.

---

## Site Pages

The public companion site contains **17 HTML pages** grouped under five primary navigation tabs:

- **[Overview (`index.html`)](./index.html)**: Framing alongside Fama (1970) and Grossman and Stiglitz (1980), five core findings, repository contents, and author details.
- **[Main Scientific Results (`results.html`)](./results.html)**: Master results page linking to four technical subpages:
  - **[Core Theorems & Dichotomy (`results-theorems.html`)](./results-theorems.html)**: Law III, Theorem A, Law IV, odd-*ψ* divergence, heavy-tail thresholds, and the open full-*A* dichotomy.
  - **[H², Chaos & IV Certificates (`results-iv.html`)](./results-iv.html)**: Outward-rounded `mpmath.iv` enclosures, 41/41 Krawczyk grid, `T4P-G4`, `T4P-G2(1)`, and `T4PP-G5` Regime II (`CERTIFIED_PASS`, `dps=90`) vs. Regime I (`0/20` unconditional; `CONDITIONAL_ON_W97_TW35`).
  - **[Lean 4 Formal Cores (`results-lean.html`)](./results-lean.html)**: 53 core standalone modules (52 active, 31,893 lines, 1,914 core declarations / 1,897 active, 196/196 historical/unshipped mutation suite, and Lean #53 partition-checker soundness).
  - **[Empirical Diagnostics (`results-empirical.html`)](./results-empirical.html)**: Kalshi, Polymarket tick-size correction, and SEC `N-CSR` 205/205 linkbase audit (Broad 90.32%, Style 76.66%) with LP Manski bounds.
- **[Implications (`implications.html`)](./implications.html)**: Pricing and threshold equations, comparative statics, and takeaways for investors, boards, venues, and regulators.
- **[How to Falsify (`falsification.html`)](./falsification.html)**: Empirical kill criteria, counterexample witness inequalities, reproduction scripts in `main`, and five retracted internal claims.
- **[Active Research Goals (`goals.html`)](./goals.html)**: Research ladder scorecard (Tier 4 AI-graded on v27/v28; zero human referee) and status of remaining open targets.
- **[Empirical Evidence (`empirical.html`)](./empirical.html)**: Findings, caveats, and corrected artifacts from Kalshi, Polymarket, and SEC EDGAR mutual-fund filings.
- **[How It Was Built (`method.html`)](./method.html)**: Four-layer verification architecture: analytic proofs, Lean 4 mechanization, interval arithmetic, and adversarial checking.
- **[Independent Model Reviews (`reviews.html`)](./reviews.html)**: Canonical `v32.0` referee prompt (`REFEREE_PROMPT_V320.md`, verbatim) and independent AI audits, including every denial of higher tiers.

---

## Five Core Findings at a Glance

1. **More strategic competitors do not drive prices to perfection (Law III).** Additional informed entrants strictly reduce individual profits and hit a uniform ceiling on total informativeness, verified in Lean 4. ([Full explanation](./finding-1-competition.html))
2. **Public order flow alone can be mathematically blind (Theorem A).** Building on Kyle (1985) and Back (1992), dynamic deviations exist whose order flow is statistically indistinguishable from background noise, while delayed fundamental verification decays exponentially. ([Full explanation](./finding-2-invisibility.html))
3. **Information production hits a sharp collapse cliff (Law IV).** Under capacity costs, monopoly error scales as a cubic function of competitive error, collapsing discontinuously beyond a critical threshold. ([Full explanation](./finding-3-collapse.html))
4. **Simple models fail twice: subtle stealth persists, and tail risk depends on what you see.** Higher-order gaps remain even after cancelling low-order leaks, and heavy-tail breaking points shift sharply with the observation channel (see [results](./results-theorems.html)). ([Full explanation](./finding-4-tails-and-stealth.html))
5. **Large-scale economic theory can have kernel-checked algebraic cores and self-correcting audits.** Core algebraic, combinatorial, spectral, and finite-state results are formalized in Lean 4 (53 core modules, 1,914 syntactic `theorem`/`lemma` declarations, 1,897 active, zero `sorry`), and flawed intermediate claims were publicly retracted. ([Full explanation](./finding-5-verification.html))

---

## Empirical Snapshot

- **Kalshi event contracts:** 1,521 events (12,841 contracts), overall Brier score `0.0289`.
- **Polymarket prediction markets:** 321 matched events (4,374 contracts), Brier score drops **30.6%** from `T−168h` to `T−24h` (*p* = `1.5×10⁻⁶`).
- **SEC EDGAR `N-CSR` mutual-fund filings:** 205 trusts, 205/205 hash-verified linkbases, **90.32% Broad linkage** (76.66% Style). The earlier bond-only outperformance figure (`+1.57%` 10Y / `+2.50%` 5Y) was retracted as a benchmark mismatch (reverses to `−1.19%` / `−0.89%` / `−0.53%`); authoritative Manski `[P5, P95] < 0` holds on `1/8` slice (`overall_pass: false`). See [empirical diagnostics](./results-empirical.html) for full FE and LP Manski tables.

---

## Open Questions

Key unresolved items remain explicitly open (details on [Main Results](./results.html) and [Goals](./goals.html)):
- **Global finite-amplitude closure (`T4P-G1` / `T4P-G5` `z>0` / `T4PP-G1`):** `T4P-G3` is complete (`800/800 PASS`), while full-*A* finite-*ε* and `0.9261%` of `T4PP-G1` remain open.
- **Unformalized prose inequalities (`T4PP-G5`):** Regime II is unconditional `CERTIFIED_PASS` (`dps=90`); Regime I is **not certified unconditionally** (`0/20` unconditional; `CONDITIONAL_ON_W97_TW35`), and the underlying 3-block filter-propagation inequality is not yet Lean-formalized.
- **Residual SEC `N-CSR` unlinked rows (`T4PP-G3`):** Broad 90.32% and Style 76.66% remain below 95%/90% targets without external prospectus parsing.
- **Endogenous non-Gaussian filtering, full continuous-time Lean 4 formalization, and independent human peer review (`[human-ref] = 0`).**

---

## How This Was Done

- **Multi-layer swarm & custom harness:** Core research and verification ran during **14-22 December 2026** across dozens of concurrent research leads (up to ~300 concurrent agents; **19,049 hours 34 minutes of parallel agent-hours** and 4,769+ git commits).
- **Models used:** Frontier models including **Astra 6.2**, **Astra 6.3**, **Carbon**, and **Fable 5.2** alongside specialist models across the **Gemini**, **Claude**, and **Codex** families.
- **Formal verification:** **Lean 4 (`v4.36.0`)** checks algebraic and finite-state cores across **53 core standalone modules** (52 active, 31,893 lines, 1,914 syntactic `theorem`/`lemma` declarations, 1,897 active; 4,570 kernel theorem constants across 71 built targets, plus `FV1993.lean` in v32.0, zero `sorry`; `lake build` emits 186 Mathlib module-system advisory hints: `consider adding module`). Continuous-time stochastic premises are taken as explicit hypotheses, and `cited/multifile/` are non-building reference snapshots. See [`method.html`](./method.html) for scope and limitations.

---

## What Is in This Repository

| Component | Contents |
| :--- | :--- |
| **Monograph & write-ups** | Compiled `v32.0` PDF (578 pp. unified monograph), main body LaTeX source tarball (`arxiv-clean-src.tar.gz`, 183 of 578 pages; technical addendum source is not shipped), and release manifest. |
| **Lean 4 formalizations** | 53 standalone Lean 4 modules (`leanprover/lean4:v4.36.0`), rational partition checker (`lean/check_g3_800_lean.py`), and module #53 audit ledger. |
| **Verification artifacts** | Shipped JSON/JSONL certificates and checkers in `verification/` (`claims_registry_v32.json`, `validate_claims_registry.py`, `g3_800_canonical_tiles.jsonl`, `g1_ledger_v32.json`, `w120_repro_g2_quadfix.json`, `verify_g5_loc_band_repaired.py`, `w133_ncen_probe.json`). Empirical raw-data and full-pipeline scripts are not yet included in the public snapshot. |
| **Reviews & prompts** | Canonical `v32.0` referee prompt (`REFEREE_PROMPT_V320.md`) with SHA-256 digest, the 3 final `v32.0` AI audit reports (`W165_*_V320_FINAL.md`, linked on `reviews.html`), and `reviews/README.md` (earlier draft-edition reports remain in the private archive). |
| **Public companion site** | This static, tracker-free companion site of 17 HTML pages (`docs/`) for journalists, economists, and researchers from neighboring fields, including `docs/the-price-of-being-right-v32.0.pdf`. |

---

## How the Results Are Verified (in Short)

- **Lean 4 (`v4.36.0`):** **53 core modules** (52 active) - **31,893 lines** - **1,914 declarations** (1,897 active) - **196/196 historical/unshipped mutation suite** - zero `sorry`.
- **Certified numerics:** **50-90 digit** outward-rounded interval arithmetic (`mpmath.iv`), incl. **`T4P-G3` 800/800 PASS**.
- **Empirical data:** **3 real-world markets** (`1,521` Kalshi events · `321` matched Polymarket events · `205` SEC mutual-fund trusts) with confounds reported openly.
- **Adversarial self-audit:** Cross-checked across multiple model families with explicit retractions. *Still missing: independent human peer review (`[human-ref] = 0`).*

---

## Author

**Sebastian Sonntag**: Post-doctoral researcher / research fellow in AI, **Tampere University** (`sebastian.sonntag@tuni.fi`). Alongside his work in artificial intelligence, he has a long-standing interest in financial markets and quantitative economics, and has been deeply fascinated by the Efficient Market Hypothesis, the question at the heart of this theory.

*Static, tracker-free companion site for GitHub Pages.*
