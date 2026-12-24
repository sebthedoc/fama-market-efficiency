# Three Lean cores added in Edition v38.0

Single files that import only Mathlib (Lean 4.36.0, Mathlib v4.36.0). In this repository they are
the `FamaV380` library of `../lakefile.lean`, so `lake build` compiles them with the other 125
modules (128 in total). The monograph PDF was typeset before this: its Lean chapter describes them as
compiled one by one, outside the 125-module build.

| Module | Statement of the text |
|---|---|
| `GapMonotonicityCore.lean` | monotonicity and unique root of the gap equation (`jmc:thm:mono`) |
| `ExcessSignCore.lean` | algebra of the sign theorem for the dynamic excess (`ld:thm:sign`, parts i, ii, iii, v) |
| `HiddenEntryRelaxationCore.lean` | relaxation inequality of the hidden-entry floor (`hf:thm:floor`), dual form |

`AxiomAudit.lean` runs `#print axioms` on 63 declarations; `axioms.log` is its output
(`propext`, `Classical.choice`, `Quot.sound` only). Reproduce from `lean/` after `lake build`:

    lake env lean v380_cores/AxiomAudit.lean

The three cores formalize statements of earlier editions. Nothing new in v38.0 is formalized.
What is assumed and what is proved in each module is stated in the section
"Three cores compiled outside the build" of the Lean chapter.
