# Lean 4 Formalization (`lean/`)

**Repository:** [https://github.com/sebthedoc/the-price-of-being-right](https://github.com/sebthedoc/the-price-of-being-right) | **Companion Site:** [https://sebthedoc.github.io/the-price-of-being-right/](https://sebthedoc.github.io/the-price-of-being-right/)

All Lean 4 files in this directory target `leanprover/lean4:v4.36.0` (see `lean-toolchain`) and the pinned Mathlib revision in `lake-manifest.json` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `inputRev = "v4.36.0"`).

## Layout and Counts

| Directory | Library Target | Files | Lines | Bytes | Notes |
| --- | --- | ---: | ---: | ---: | --- |
| `modules/` | `Fama` | 53 | 31,893 | 1,516,054 | Core standalone modules (`#1`-`#53`; `#43`-`#45` patched). Zero `sorry`/`admit`/`axiom`/`native_decide`. |
| `cited/standalone/` | `FamaCited` | 18 | 10,666 | 501,645 | 16 additional Mathlib-only modules cited in the monograph plus `ReversalBasic.lean` (disclosure reversal `f_1` core) and `FV1993.lean` (`Fama.Core3.Reversal.R_FV_case3_le`, Foster-Viswanathan one-period bounds). Zero `sorry`/`admit`/`axiom`/`native_decide`. |
| `cited/multifile/` | *(non-building reference snapshot)* | 8 | 4,236 | 209,631 | 8 cited modules that import upstream `Fama.*` modules from the full private library. Zero `sorry`/`admit`/`axiom`/`native_decide`; excluded from `defaultTargets` and do not build standalone in this snapshot. |
| **Total** | | **79** | **46,795** | **2,227,330** | All 71 standalone modules (`Fama` + `FamaCited`) build cleanly via `lake build`. |

## Setup and Verification

From inside `lean/`:

```bash
# Fetch prebuilt Mathlib oleans matching lake-manifest.json
lake exe cache get

# Build all 71 standalone modules (53 core + 18 cited standalone)
lake build

# Type-check any individual standalone module
lake env lean modules/RationalPartitionG3.lean
lake env lean cited/standalone/LawICore.lean
lake env lean cited/standalone/ReversalBasic.lean
lake env lean cited/standalone/FV1993.lean
```

## Multi-file Cited Modules (`cited/multifile/`)

The 8 files under `cited/multifile/` are preserved verbatim from the full development library so that every cited theorem file is inspectable in the public snapshot. Each compiled with exit code 0 on Lean 4.36.0 against the full upstream `Fama.*` tree (with 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`). They are excluded from `defaultTargets` because the following internal `Fama.*` imports are not bundled in this public snapshot:

- `cited/multifile/M5/BandThmAKalmanFam.lean` imports `Fama.M5.BandThmAKalman2`
- `cited/multifile/M5/SpectralGap.lean` imports `Fama.M5.ThmQpp`
- `cited/multifile/Theorem2.lean` imports `Fama.Gap`
- `cited/multifile/ThmJ/Cap.lean` imports `Fama.ThmJ.{Base, Equilibrium, Limit, Lemma3, Staircase, Phi, Mandate, MandateUniq}`
- `cited/multifile/ThmJ/G2TopoFree.lean` imports `Fama.M5.G2Sandwich`, `Fama.ThmJ.{G2Branch, G2Branch2, G2Topo, G2TopoN, G2TopoEq, G2TopoSphere}`
- `cited/multifile/ThmJ/G2TopoSharp.lean` imports `Fama.M5.G2Sandwich`, `Fama.ThmJ.{G2Branch, G2Branch2, G2Topo, G2TopoN, G2TopoEq, G2TopoSphere, G2TopoFree}`
- `cited/multifile/ThmJ/KyleEquilibrium.lean` imports `Fama.ThmJ.BackOptimality`
- `cited/multifile/ThmJ/KyleLimit.lean` imports `Fama.ThmJ.KyleEquilibrium`

Two other `.lean` strings appearing in the v31.6 PDF text are not standalone project files: `Real.lean` (a Mathlib file path) and `maxiLawICore.lean` (a PDF two-column extraction merge adjacent to `LawICore.lean`). The ephemeral negative mutation-test file `w56_fd_mut_30b9x4uj.lean` is intentionally not shipped.

## Exact Rational Partition Check (G3)

From the repository root, run the exact-rational mirror of module #53 (`RationalPartitionG3.lean`):

```bash
python3 -B lean/check_g3_800_lean.py
```

By default this checks `verification/g3_800_canonical_tiles.jsonl` (800 canonical tiles on `[9/50, 11/50]`) and verifies that all mutation checks are rejected. Both `RationalPartitionG3.lean` and this Python mirror verify rational partition contiguity and the sign of externally supplied per-tile upper bounds (`hencl`); the upstream `mpmath.iv` tile generator is not shipped in this public snapshot.
