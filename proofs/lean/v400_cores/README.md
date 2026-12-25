# Two Lean cores added in Edition v40.0

Single files that import only Mathlib (Lean 4.36.0, Mathlib v4.36.0). In this repository they are
the `FamaV400` library of `../lakefile.lean`, so `lake build` compiles them with the rest of the tree
(edition v40.0 had 133 modules).

| Module | Statement of the text |
|---|---|
| `ReversePinskerSimplexCore.lean` | `KL(P‖q) ≤ L(q_min) χ²(P‖q)` on every finite simplex with at least two states, the equality cases, and minimality of the constant (`lv:thm:K`) |
| `JacobiLotCornerCore.lean` | tridiagonal round-trip identity and pivot test (`igr:thm:chain`), transition identities (`igr:lem:id`), equivalence of the gap certificates (`igr:thm:gap`), shape lemma (`igr:lem:L`), lot-corner theorem (`igr:thm:lot`) |

`AxiomAudit.lean` runs `#print axioms` on all 77 public declarations; `axioms.log` is its output
(`propext`, `Classical.choice`, `Quot.sound` only).

Reproduce the audit from `proofs/lean/` after `lake build` with `lake env lean v400_cores/AxiomAudit.lean`,
or compile the two files on their own, with `MATHLIB_ROOT` a Lake project that has Mathlib v4.36.0 built:

    MATHLIB_ROOT=/path/to/lake/project sh build.sh

Not formalised: existence of a transition path (every theorem about paths is conditional on a `Path`
structure, and these two files construct no instance; edition v41.0
proves existence of transition paths in `../v410_cores/TransitionPathCore.lean`), the capacity condition, the step from "no profitable round
trip" to equilibrium, and the extension of the pivot test from finitely supported order sequences to all
square-summable ones. Details are in the section on the `FamaV400` library of the Lean chapter.
