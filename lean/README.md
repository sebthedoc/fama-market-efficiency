# Lean 4 Formalization (`lean/`)

All 53 Lean 4 modules under `modules/` target `leanprover/lean4:v4.36.0` (see `lean-toolchain`) and the pinned Mathlib revision in `lake-manifest.json` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `inputRev = "v4.36.0"`).

## Setup and Verification

From inside `lean/`:

```bash
# Fetch prebuilt Mathlib oleans matching lake-manifest.json
lake exe cache get

# Type-check any individual module under modules/
lake env lean modules/<file>.lean
```

For example:

```bash
lake env lean modules/RationalPartitionG3.lean
lake env lean modules/FullADichotomy.lean
lake env lean modules/FiniteHorizonZeroShift.lean
lake env lean modules/DuncanKailathCausal.lean
```

> Note: `modules/` contains the 53 standalone formalization files (`1,516,054` bytes total). Modules #43–#45 (`FullADichotomy.lean`, `FiniteHorizonZeroShift.lean`, `DuncanKailathCausal.lean`) are the patched versions.

## Exact Rational Partition Check (G3)

From the repository root, run the exact-rational mirror of module #53 (`RationalPartitionG3.lean`):

```bash
python3 -B lean/check_g3_800_lean.py
```

By default this checks `verification/g3_800_canonical_tiles.jsonl` (800 canonical tiles on `[9/50, 11/50]`) and verifies that all mutation checks are rejected.
