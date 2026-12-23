# The Price of Being Right

**From Hypothesis to Quantitative Theory: The Limits of Market Efficiency**

For more than fifty years, financial economics has rested on two foundational pillars: Fama's (1970) Efficient Market Hypothesis and Grossman and Stiglitz's (1980) landmark theorem on the paradox of costly information. Together, they established both why markets tend toward efficiency and why perfection is fundamentally impossible. Yet neither gave a quantitative theory of where the boundary actually lies.

*The Price of Being Right* builds directly on both foundations to develop a **unified, quantitative theory** of the limits of market efficiency, presented as an open **570-page monograph** (154 unique references), backed by **31,894 historical lines of Lean 4 code** (**1,920 machine-checked theorems & lemmas**, declarations audited for axiom dependencies, zero `sorry`), outward-rounded interval arithmetic, and evidence from three real-world market settings alongside 120 verified empirical and foundational studies.

- **Author:** Sebastian Sonntag, Tampere University (`sebastian.sonntag@tuni.fi`)
- **Edition:** `v31.5` (570 pp., 23 December 2026)
- **Download:** [`monograph/umbrella-astra-v315-2026-12-23.pdf`](monograph/umbrella-astra-v315-2026-12-23.pdf) (also bundled at [`docs/monograph-v315.pdf`](docs/monograph-v315.pdf))
- **Companion site:** [`docs/index.html`](docs/index.html) (17 HTML pages, tracker-free; also [`docs/README.md`](docs/README.md))
- **Human peer review:** Zero external human peer review (`[human-ref] = 0`). The tag `[human-ref]` denotes independent external human peer-referee reports, as distinct from automated Lean 4 checks, numerical certificates, and AI-assisted adversarial audits.

> **Call for Community Review:** Mathematicians, financial economists, econometricians, and Lean 4 specialists are warmly invited to inspect the proofs, challenge the assumptions, reproduce the checks, and report errors or counterexamples via [GitHub Issues](https://github.com/sebthedoc/fama-market-efficiency/issues) or at `sebastian.sonntag@tuni.fi`.

## Seven sharp counterintuitive implications

1. **Faster trading can lock in a 1/3 error:** non-commuting limits leave 1/3 of prior uncertainty (vs. 0 in the opposite order).
2. **Better public disclosure can worsen accuracy:** Disclosure Reversal raises forecast error by up to +2/3 of variance near entry thresholds.
3. **Cube-root scaling ($V_1^3 = V_0^2 V_\infty$):** a 1,000x drop in competitive error (to 0.1%) shrinks monopoly error only 10x (to 10%).
4. **Fold bifurcation ($F_c$):** active pricing looks healthy until it collapses abruptly with no smooth warning.
5. **One-trick surveillance is ~20x too loose:** `0.40 -> 7.64 -> [8.86, 8.90]`, and order flow alone can carry literally `KL = TV = 0`.
6. **Two-sided tail safety reverses in real time:** 87.2% future info at Witness 5 shifts the critical index from `3.0002` to `5.2247` (crossing equity tails $\alpha \approx 3\text{--}4$).
7. **SEC XML benchmark ceiling:** `0/296 othInd` in `N-PORT-P` / index-only `N-CEN Item C.3(b)` caps zero-heuristic linkage at `~90.3%` (`90.32%`).

## Repository Layout

| Directory | Contents |
|---|---|
| [`monograph/`](monograph/) | Compiled `v31.5` PDFs (`umbrella-astra-v315-2026-12-23.pdf`, 570 pp.; `umbrella-astra-v315-part2-standalone.pdf`, 386 pp.; `umbrella-arxiv-clean-v315-2026-12-23.pdf`, Part I, 183 pp.), Part I LaTeX source archive (`arxiv-clean-src.tar.gz`; Part II source is not yet included), and build provenance manifest (`MANIFEST_V315_PUBLIC.json`). |
| [`lean/`](lean/) | All 53 standalone Lean 4 modules (`#1-#53`) under `lean/modules/` (`1,516,054` bytes, patched `#43-#45`), `lakefile.toml`, `lake-manifest.json`, pinned `lean-toolchain` (`leanprover/lean4:v4.36.0`), exact rational partition checker (`check_g3_800_lean.py`), and module #53 audit ledger (`audit_w130_lean53.json`). No `.lake/` build caches are committed. |
| [`verification/`](verification/) | Canonical machine-checkable numerical certificates and claims registry: the 800-tile `T4P-G3` partition (`g3_800_canonical_tiles.jsonl`, `w121_g3_800_summary.json`), `G2` quadrature reproducibility ledger (`w120_repro_g2_quadfix.json`), `G1` ledger (`g1_ledger_v32.json`), repaired `T4PP-G5` localization-band verifier and output (`verify_g5_loc_band_repaired.py`, `w143_g5_loc_band_repaired.json`, plus `upstream/`), `w133_ncen_probe.json`, and `v3.2` claims registry with validator (`claims_registry_v32.json`, `validate_claims_registry.py`). |
| [`reviews/`](reviews/) | Canonical `v31.5` referee prompt (`prompts/REFEREE_PROMPT_V315.md`, SHA-256 `f8791331d3508bfaa4e8249d788ee402a555c00b79ba7d02769f2bc35e9a838e`, block SHA-256 `0be8f107b9a1af06be572d1462fc3b5257df56206b992744d60a118f49eddaef`), archived pre-canonical audits (`precanonical-audits-v313-v314/`), and the three `v31.5` referee reports (`v315-canonical-round/`). |
| [`docs/`](docs/) | Static public companion site (17 HTML pages, `.nojekyll`, CSS, Markdown guides, and bundled `docs/monograph-v315.pdf`). |

## Quick Verification

- Check the canonical referee prompt digest:
  ```sh
  cd reviews/prompts && shasum -a 256 -c REFEREE_PROMPT_V315.sha256
  ```
- Run the exact-Fraction `T4P-G3` 800-tile partition checker:
  ```sh
  python3 -B lean/check_g3_800_lean.py
  ```
- Run the `v3.2` claims registry validator:
  ```sh
  python3 -B verification/validate_claims_registry.py
  ```
- Re-run the repaired `T4PP-G5` localization-band verifier (without overwriting the shipped certificate):
  ```sh
  python3 -B verification/verify_g5_loc_band_repaired.py --no-write
  ```

## Branch History

`main` starts from a single consolidated public commit chain. Prior development history, internal working files, and earlier draft reports are preserved in a private archive and are not part of the public repository.
