# Lean 4 Formalization (`proofs/lean/`)

**Repository:** [https://github.com/sebthedoc/the-price-of-being-right](https://github.com/sebthedoc/the-price-of-being-right) | **Companion Site:** [https://sebthedoc.github.io/the-price-of-being-right/](https://sebthedoc.github.io/the-price-of-being-right/)

All Lean 4 files in this directory target `leanprover/lean4:v4.36.0` (see `lean-toolchain`) and the pinned Mathlib revision in `lake-manifest.json` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `inputRev = "v4.36.0"`).

Until edition `v49.1` the Lean files stood in `lean/`. Addresses that begin with `lean/` in the book, in the registers of claims and in the bridge now begin with `proofs/lean/`.

## Layout and Counts

| Directory | Library Target | Files | Lines | Bytes | Notes |
| --- | --- | ---: | ---: | ---: | --- |
| `modules/` | `Fama` | 71 | 43,678 | 2,049,107 | Core modules. |
| `cited/standalone/` | `FamaCited` | 18 | 10,651 | 499,968 | Mathlib-only modules cited in the monograph, including `ReversalBasic.lean` (disclosure reversal `f_1` core) and `FV1993.lean` (Foster-Viswanathan one-period bounds). |
| `cited/multifile/Fama/` | `FamaMultifile` | 36 | 14,220 | 704,988 | 8 cited modules and the 28 `Fama.*` modules they import. |
| `v380_cores/` | `FamaV380` | 3 | 735 | 32,113 | Mathlib-only cores added in edition v38.0. |
| `v390_cores/` | `FamaV390` | 3 | 1,013 | 44,147 | Mathlib-only cores added in edition v39.0. |
| `v400_cores/` | `FamaV400` | 2 | 2,652 | 118,009 | Mathlib-only cores added in edition v40.0. |
| `v410_cores/` | `FamaV410` | 3 | 2,969 | 144,794 | Mathlib-only cores added in edition v41.0. |
| **Total** | | **136** | **75,918** | **3,593,126** | Zero `sorry`/`admit`/`axiom`/`native_decide`. |

The 136 files hold 4,132 `theorem` and `lemma` source declarations.

All seven libraries are default targets in `lakefile.lean`. A full build of this tree was run on 24 December 2026 on macOS (arm64) with leanprover/lean4:v4.36.0, from the Lean sources of edition v41.0: `lake build` completed successfully (18528 jobs, Mathlib taken from its prebuilt cache, all project modules compiled from source). An axiom check of every declaration in each of the 136 modules (10,646 constants) found only `propext`, `Classical.choice` and `Quot.sound`. GitHub Actions is configured to build all 136 and to run the axiom audits of the v38.0, v39.0 and v40.0 cores.

## Setup and Verification

From inside `proofs/lean/`:

```bash
# Fetch prebuilt Mathlib oleans matching lake-manifest.json
lake exe cache get

# Build all 136 modules
lake build

# Type-check any individual module
lake env lean modules/RationalPartitionG3.lean
lake env lean cited/standalone/LawICore.lean
lake env lean cited/standalone/FV1993.lean
```

## Multi-file Cited Modules (`cited/multifile/`)

Module paths match module names: `cited/multifile/Fama/...` provides `Fama.*`. The 8 cited targets are:

- `Fama/M5/BandThmAKalmanFam.lean`
- `Fama/M5/SpectralGap.lean`
- `Fama/Theorem2.lean`
- `Fama/ThmJ/Cap.lean`
- `Fama/ThmJ/G2TopoFree.lean`
- `Fama/ThmJ/G2TopoSharp.lean`
- `Fama/ThmJ/KyleEquilibrium.lean`
- `Fama/ThmJ/KyleLimit.lean`

The remaining 28 files are their dependencies.

## Exact Rational Partition Check (G3)

From the repository root, run the exact-rational mirror of `RationalPartitionG3.lean`:

```bash
python3 -B proofs/lean/check_g3_800_lean.py
```

By default this checks `verification/g3_800_canonical_tiles.jsonl` (800 canonical tiles on `[9/50, 11/50]`) and verifies that all mutation checks are rejected. Both `RationalPartitionG3.lean` and this Python mirror verify rational partition contiguity and the sign of externally supplied per-tile upper bounds (`hencl`), but they do not recompute those bounds.

## Certificate Generators

Programs for the Section 1.26 certificates and Certificates 8.22 to 8.25 are in `verification/generators/`. State of the reruns from the distributed copies (Table 8.1 of the monograph lists Certificates 8.22 to 8.25):

- **Section 1.26, 8.22 and 8.23:** rerun, same values. Certificate 8.23 is carried by `cert5_23/remainder_823.py`, which runs `verify_slope_823.py` first.
- **8.24:** carried by `outer_g4_window.py` and `inner_g4_window.py` in `cert5_24/`, rerun with the same values. Of the earlier test at horizon 160, items 1 and 4 were rerun. Items 2 and 3 rest on recorded runs only; their recalibration equations are not the first-order conditions, and the certificate does not use them.
- **8.25:** all 800 tiles have been regenerated with the distributed generator and agree with the record in every field except elapsed time. Tiles 0 to 437 use `te_comp=3`, `te_hess=4` and tiles 438 to 799 use `te_comp=6`, `te_hess=8`; the later-batch settings are inferred from the matches.
- The reruns use the same programs, and the `repro_*` scripts reuse the numerical routines of the original generators, so none of them is an independent implementation.
- The programs certify numerics. The analytic reductions from the enclosures to the objects in the definitions are proved in the text (for Certificates 8.23 to 8.25 in an appendix of Part 8), and the one for the three-pole lower bound of Certificate 8.22 in "Results kept from the workshop" (`findings/`).
