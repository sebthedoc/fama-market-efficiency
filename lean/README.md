# Lean 4 Formalization (`lean/`)

**Repository:** [https://github.com/sebthedoc/the-price-of-being-right](https://github.com/sebthedoc/the-price-of-being-right) | **Companion Site:** [https://sebthedoc.github.io/the-price-of-being-right/](https://sebthedoc.github.io/the-price-of-being-right/)

All Lean 4 files in this directory target `leanprover/lean4:v4.36.0` (see `lean-toolchain`) and the pinned Mathlib revision in `lake-manifest.json` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `inputRev = "v4.36.0"`).

## Layout and Counts

| Directory | Library Target | Files | Lines | Bytes | Notes |
| --- | --- | ---: | ---: | ---: | --- |
| `modules/` | `Fama` | 71 | 43,682 | 2,049,352 | Core modules. |
| `cited/standalone/` | `FamaCited` | 18 | 10,651 | 499,968 | Mathlib-only modules cited in the monograph, including `ReversalBasic.lean` (disclosure reversal `f_1` core) and `FV1993.lean` (Foster-Viswanathan one-period bounds). |
| `cited/multifile/Fama/` | `FamaMultifile` | 36 | 14,220 | 704,988 | 8 cited modules and the 28 `Fama.*` modules they import. |
| **Total** | | **125** | **68,553** | **3,254,308** | Zero `sorry`/`admit`/`axiom`/`native_decide`. |

The 125 files hold 3,860 `theorem` and `lemma` source declarations (3,002 and 858).

All three libraries are default targets in `lakefile.lean`. A full `lake build` of a copy of this tree finished with exit code 0 (18,502 jobs, Mathlib reused), and importing all 125 modules into one environment produced no duplicate declaration names.

## Setup and Verification

From inside `lean/`:

```bash
# Fetch prebuilt Mathlib oleans matching lake-manifest.json
lake exe cache get

# Build all 125 modules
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

From the repository root, run the exact-rational mirror of module #53 (`RationalPartitionG3.lean`):

```bash
python3 -B lean/check_g3_800_lean.py
```

By default this checks `verification/g3_800_canonical_tiles.jsonl` (800 canonical tiles on `[9/50, 11/50]`) and verifies that all mutation checks are rejected. Both `RationalPartitionG3.lean` and this Python mirror verify rational partition contiguity and the sign of externally supplied per-tile upper bounds (`hencl`), but they do not recompute those bounds.

## Certificate Generators

Generator scripts for the Section 4.4 certificates and Certificates 5.22 to 5.25 are in `verification/generators/`. Limits:

- **5.25:** `35` of the `800` tiles have been regenerated from the published copy and agree with the record in every field except elapsed time (11 in an earlier sample, 24 in a later one); tiles 0 to 437 use `te_comp=3`, `te_hess=4` and tiles 438 to 799 use `te_comp=6`, `te_hess=8` (the later-batch settings are inferred from these matches). The other `765` tiles have not been regenerated.
- **5.24, items 2 and 3:** these rest on recorded runs of the original programs and were not rerun from the published copies.
- The `repro_*` scripts reuse the numerical routines of the original generators, so they are not independent implementations.
- The programs certify numerics, not the analytic reductions from the enclosures to the objects in the definitions.
