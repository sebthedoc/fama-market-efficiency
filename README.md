# Open Working Monograph v31.5

**Limits of Market Efficiency: Formal Bounds, Structural Impossibility, and Verified Computation**

This repository contains the canonical public release of **Open Working Monograph v31.5** (570 pages; `[human-ref] = 0`).

All theorems, certificates, Lean 4 modules, review prompts, and documentation pages in this `main` branch are organized for independent verification and full-repository auditing.

## Repository Layout

| Directory | Contents |
|---|---|
| [`monograph/`](monograph/) | Compiled `v31.5` PDFs (`umbrella-astra-v315-2026-12-23.pdf`, `umbrella-arxiv-clean-v315-2026-12-23.pdf`, `umbrella-astra-v315-part2-standalone.pdf`), clean LaTeX source archive (`arxiv-clean-src.tar.gz`), and sanitized public release manifest (`MANIFEST_V315_PUBLIC.json`). |
| [`lean/`](lean/) | All 53 standalone Lean 4 modules (`#1–#53`) under `lean/modules/`, pinned `lean-toolchain` (`leanprover/lean4:v4.36.0`), exact rational partition checker (`check_g3_800_lean.py`), and machine-readable audit ledger (`audit_w130_lean53.json`). No `.lake/` build caches are committed. |
| [`verification/`](verification/) | Canonical machine-checkable numerical certificates and claims registry: the 800-tile `T4P-G3` partition (`g3_800_canonical_tiles.jsonl`, `w121_g3_800_summary.json`), `G2` quadrature reproducibility ledger (`w120_repro_g2_quadfix.json`), `G1` ledger (`g1_ledger_v32.json`), repaired `T4PP-G5` localization-band verifier and output (`verify_g5_loc_band_repaired.py`, `w143_g5_loc_band_repaired.json`), `T5` non-central gap probe (`w133_ncen_probe.json`), and `v3.2` claims registry with validator (`claims_registry_v32.json`, `validate_claims_registry.py`). |
| [`reviews/`](reviews/) | Canonical `v31.5` referee prompt (`prompts/REFEREE_PROMPT_V315.md`) with SHA-256 digest (`prompts/REFEREE_PROMPT_V315.sha256`), archived pre-canonical audits from `v31.3–v31.4` (`v31-v313-precanonical-audits/`), and placeholder directory for the paired canonical `v31.5` referee round (`v315-canonical-round/`). |
| [`docs/`](docs/) | Static public documentation site (21 files including `.nojekyll`, HTML overview pages, CSS, and Markdown guides). |

## Release Highlights

- **Monograph:** `v31.5` full working monograph (570 pages), standalone Part 2, and arXiv-clean edition with source tarball.
- **Unresolved human references:** `[human-ref] = 0`.
- **Lean 4 formalization:** 53 standalone modules (`leanprover/lean4:v4.36.0`) covering structural theorems, minimax ceilings, causal bridges, and the rational partition checker (`RationalPartitionG3.lean`).
- **Numerical certificates:** Exact rational / arbitrary-precision interval-arithmetic verification artifacts with independent validator scripts.
- **Canonical review prompt:** Frozen `REFEREE_PROMPT_V315.md` with recorded SHA-256 checksum (`f8791331d3508bfaa4e8249d788ee402a555c00b79ba7d02769f2bc35e9a838e`).

## Quick Verification

- Check the canonical referee prompt digest:
  ```sh
  cd reviews/prompts && shasum -a 256 -c REFEREE_PROMPT_V315.sha256
  ```
- Inspect the `v3.2` claims registry validator:
  ```sh
  python3 verification/validate_claims_registry.py
  ```
- Inspect the sanitized public manifest:
  ```sh
  cat monograph/MANIFEST_V315_PUBLIC.json
  ```

## Branch History

Prior historical development branches are preserved in local read-only archive tags rather than on `main`, so that `main` stays minimal, reproducible, and ready for public inspection.
