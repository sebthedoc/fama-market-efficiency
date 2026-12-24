# Three Lean cores added in Edition v39.0

Single files that import only Mathlib (Lean 4.36.0, Mathlib v4.36.0). In this repository they are
the `FamaV390` library of `../lakefile.lean`, so `lake build` compiles them with the other 128
modules (131 in total). The monograph PDF was typeset before this: its Lean chapter describes them as
compiled one by one, outside the 128-module build.

| Module | Statement of the text |
|---|---|
| `RoundTripCertificateCore.lean` | round-trip certificate, strictness (`θ_t ≠ 0`), convergence and two-date necessary condition (`jbs:prop:path`(d)) |
| `ReversePinskerBinaryCore.lean` | two-state sharp reverse Pinsker `KL ≤ L(q_min) χ²` (`ld:thm:log`(iii), `lv:lem:two`) and symmetric binary report bound (`lv:prop:bin`) |
| `CubicInsiderCapCore.lean` | precise-research cubic numerator `-6N³ + 22N² - N + 1` and `N ≤ 3` sign cutoff on the closure family (`ji:thm:limit`) |

`AxiomAudit.lean` runs `#print axioms` on 50 public declarations; `axioms.log` is its output
(`propext`, `Classical.choice`, `Quot.sound` only). Reproduce from `lean/` after `lake build`:

    lake env lean v390_cores/AxiomAudit.lean

The three cores formalize statements of earlier editions. Nothing new in the v39.0 theory sections
(push decoys, independent signals at generic costs) is formalized. What is assumed and what is proved
in each module is stated in the final section of the Lean chapter.
