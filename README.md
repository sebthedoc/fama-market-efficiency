# The Price of Being Right: A Quantitative Theory of the Limits of Market Efficiency

**Author:** Sebastian Sonntag (Tampere University, `sebastian.sonntag@tuni.fi`)
**Edition:** Open Working Monograph `v31.5` (570 pages, 23 December 2026)
**Companion site:** [`docs/index.html`](docs/index.html) (17 HTML pages, tracker-free; also [`docs/README.md`](docs/README.md))

## Abstract

Building on Fama (1970) and Grossman and Stiglitz (1980), this theory asks where the quantitative boundary of market efficiency lies when information, capacity, and verification are costly. The core idea is to analyze strategic timing games, order-flow invisibility, and heavy-tailed observation channels using exact variational, spectral, and interval-arithmetic bounds rather than qualitative metaphors. The monograph proves uniform ceilings on informativeness under strategic entry (Law III), characterizes off-equilibrium deviation fibers invisible to public order flow alone (Theorem A, building on Kyle 1985 and Back 1992), establishes a discontinuous collapse cliff under capacity costs (Law IV), and quantifies how stealth and heavy-tail breaking points shift with the observation channel. Finite-dimensional algebraic, spectral, eigenvalue, and logical cores are mechanized across 53 standalone Lean 4 modules (`leanprover/lean4:v4.36.0`, 0 `sorry`), paired with outward-rounded `mpmath.iv` numerical certificates and an 800-tile exact rational partition check. Key theoretical targets remain open, including global finite-amplitude closure outside restricted subclasses, full continuous-time SPDE formalization, and complete deterministic linkage of residual SEC `N-CSR` filings.

No part of this work has been reviewed by a human referee (`[human-ref] = 0`). The tag `[human-ref]` denotes independent external human peer-referee reports, as distinct from automated Lean 4 checks, numerical certificates, and AI-assisted adversarial audits.

## Repository Layout

| Directory | Contents |
|---|---|
| [`monograph/`](monograph/) | Compiled `v31.5` PDFs (`umbrella-astra-v315-2026-12-23.pdf`, 570 pp.; `umbrella-astra-v315-part2-standalone.pdf`, 386 pp.; `umbrella-arxiv-clean-v315-2026-12-23.pdf`, Part I, 183 pp.), Part I LaTeX source archive (`arxiv-clean-src.tar.gz`, Part I (183 pp.) + LaTeX source; Part II source is not yet included), and build provenance manifest (`MANIFEST_V315_PUBLIC.json`). |
| [`lean/`](lean/) | All 53 standalone Lean 4 modules (`#1-#53`) under `lean/modules/`, pinned `lean-toolchain` (`leanprover/lean4:v4.36.0`), exact rational partition checker (`check_g3_800_lean.py`), and module #53 audit ledger (`audit_w130_lean53.json`). No `.lake/` build caches are committed. |
| [`verification/`](verification/) | Canonical machine-checkable numerical certificates and claims registry: the 800-tile `T4P-G3` partition (`g3_800_canonical_tiles.jsonl`, `w121_g3_800_summary.json`), `G2` quadrature reproducibility ledger (`w120_repro_g2_quadfix.json`), `G1` ledger (`g1_ledger_v32.json`), repaired `T4PP-G5` localization-band verifier and output (`verify_g5_loc_band_repaired.py`, `w143_g5_loc_band_repaired.json`), `T5` non-central gap probe (`w133_ncen_probe.json`), and `v3.2` claims registry with validator (`claims_registry_v32.json`, `validate_claims_registry.py`). |
| [`reviews/`](reviews/) | Canonical `v31.5` referee prompt (`prompts/REFEREE_PROMPT_V315.md`) with SHA-256 digest (`prompts/REFEREE_PROMPT_V315.sha256`), archived pre-canonical audits from `v31.3-v31.4` (`precanonical-audits-v313-v314/`), and placeholder directory for the paired canonical `v31.5` referee round (`v315-canonical-round/`). |
| [`docs/`](docs/) | Static public companion site (17 HTML pages, `.nojekyll`, CSS, Markdown guides, and bundled `docs/monograph-v315.pdf`). |

## Release Highlights

- **Monograph:** `v31.5` unified open monograph (570 pp. = 1 cover + 183 Part I + 386 Part II), standalone Part II (386 pp.), and arXiv-clean Part I (183 pp.) + LaTeX source (`arxiv-clean-src.tar.gz`; Part II source is not yet included).
- **Human peer review:** Zero external human peer review (`[human-ref] = 0`; all reviews to date are AI referee audits).
- **Lean 4 formalization:** 53 standalone modules (`leanprover/lean4:v4.36.0`) covering structural theorems, minimax ceilings, causal bridges, and the rational partition checker (`RationalPartitionG3.lean`).
- **Numerical certificates:** Exact rational and outward-rounded interval-arithmetic artifacts, plus the `v3.2` claims registry.
- **Canonical review prompt:** Frozen `REFEREE_PROMPT_V315.md` with recorded SHA-256 checksum (`f8791331d3508bfaa4e8249d788ee402a555c00b79ba7d02769f2bc35e9a838e`).

## Quick Verification

- Check the canonical referee prompt digest:
  ```sh
  cd reviews/prompts && shasum -a 256 -c REFEREE_PROMPT_V315.sha256
  ```
- Run the exact-Fraction `T4P-G3` 800-tile partition checker:
  ```sh
  python3 lean/check_g3_800_lean.py --tiles verification/g3_800_canonical_tiles.jsonl
  ```
- Inspect the `v3.2` claims registry validator:
  ```sh
  python3 verification/validate_claims_registry.py
  ```
- Inspect the public build provenance manifest:
  ```sh
  cat monograph/MANIFEST_V315_PUBLIC.json
  ```

## Branch History

`main` starts from a single consolidated commit. Prior development history, internal working files, and earlier draft reports are preserved in a private archive and are not part of the public repository.
