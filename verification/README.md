# Checks

What stands here, and where to begin:

- [`ledger/`](ledger/): what has been checked, when and how, by which AI where that was recorded, and what still waits. Look there before you check something.
- The registers of claims, one record for each statement, with the kind of evidence behind it: [`claims_v410.json`](../releases/claims/claims_v410.json) (the book and its parts), [`claims_v411.json`](../releases/claims/claims_v411.json) (the new results as they were in `v41.1`), [`claims_v412.json`](../releases/claims/claims_v412.json) (the core text and the new results), [`releases/claims/claims_how_wrong.json`](../releases/claims/claims_how_wrong.json) (*How wrong can a price be?*) and [`releases/claims/claims_works.json`](../releases/claims/claims_works.json) (two companion works). The other companion works, the record and the reviews have none.
- [`generators/`](generators/): the programs behind computer-assisted steps and tables, with their saved outputs. The check programs of *How wrong can a price be?* and of the companion works stand beside their sources under the chapters of the [`monograph/`](../monograph/).
- [`../proofs/lean/`](../proofs/lean/): the proofs checked by the proof assistant Lean, and the [bridge](../proofs/LEAN_PROSE_BRIDGE.md) that says what stays in prose.
- `readme_figures.py`, `pages.json`, `work.json`: the figures on the front page and on the site, computed by program.

No human referee has examined the work so far.

## How to Review This Work

> **How to review the book of proofs properly:** *The Price of Being Right* (`proofs/the-theory-as-one-book.pdf`) is 1318 pages long and ships with about 76,000 lines of Lean 4 plus Python interval-arithmetic verification scripts. **Uploading the PDF alone to a plain chat interface typically reads only the introduction and summary tables.** For a real technical review, use an agent harness or a local repository checkout so the reviewer can read full proofs and run the checks directly. Start at:
>
> - [`llms.txt`](../llms.txt) for a concise map of what is proved, certified, and open
> - [`proofs/src/`](../proofs/src/) for the full LaTeX source (chapters, appendices, and bibliography)
> - [`claims_v410.json`](../releases/claims/claims_v410.json) for structured headline claims, evidence tiers, and source bindings
> - [`LEAN_PROSE_BRIDGE.md`](../proofs/LEAN_PROSE_BRIDGE.md) for the exact boundary between each Lean 4 core and what remains in prose
> - [`Makefile`](../Makefile) for one-command local checks (`make verify-fast`, `make verify-docs`, `make verify-lean-scan`, `make verify-lean`, `make verify-certs`)

> **Call for Community Review:** This is an open research project with **no external human referee reports so far** (`[human-ref] = 0`; Lean 4 checks, numerical certificates and AI-assisted audits do not count as such). Mathematicians, financial economists, econometricians and Lean 4 specialists are warmly invited to inspect the proofs, challenge the assumptions, reproduce the checks, and report errors or counterexamples via [GitHub Issues](https://github.com/sebthedoc/the-price-of-being-right/issues) or at `sebastian.sonntag@tuni.fi`.

| **1318 pp.** | **75,918 Lean lines** | **4,132 decls** | **288 refs** |
| :---: | :---: | :---: | :---: |
| The book of proofs, edition `v41.0` | Lean 4 source, comments and blank lines included; no `sorry` | `theorem` and `lemma` source declarations | Bibliography entries |

No evaluation of `v41.0` is claimed. The AI evaluations in `releases/evaluations/` and on the Reviews page of the companion site are of editions `v40.0` and `v40.1`.

## Kinds of evidence

- **Lean 4 kernel proofs:** algebraic and finite-state cores. A Lean check certifies the core it names, not the whole continuous-time theorem.
- **Interval certificates:** selected inequalities and constants at stated calibrations, with outward-rounded arithmetic.
- **Analytic proofs:** the remaining arguments, in prose.
- **Empirical diagnostics:** descriptive summaries from two prediction-market venues (Part 9) and shareholder reports of 205 mutual-fund trusts.

## Lean 4

About 76,000 lines of Lean 4 in seven libraries, with 4,132 theorem and lemma declarations and no `sorry`, `admit`, `native_decide` or declared axiom. Lean certifies algebraic and finite-state cores, not the continuous-time theorems. A Lean check certifies the core it names. The two cores added in `v41.0` cover no profitable round trips for two or more insiders when the value coefficients are bounded, and existence of transition paths; a further module proves a discrete-time information identity. Details in [`proofs/lean/README.md`](../proofs/lean/README.md).

A second, small Lean project, for Appendices A and D of *How wrong can a price be?*, is in [`proofs/lean-from-the-works/`](../proofs/lean-from-the-works/) and is not in these counts.

The Lean files of the solved open problems are in [`proofs/open-problems-solved/`](../proofs/open-problems-solved/), one for each problem, and are not in these counts either. `make verify-open-problems` runs them and prints the axioms behind their theorems.

## Reproducibility

- Section 1.26 and Certificates 8.22 and 8.23: the generators were rerun from the distributed copies and reproduce the recorded values.
- Certificate 8.24 is carried by `outer_g4_window.py` and `inner_g4_window.py` in `verification/generators/cert5_24/`, and Certificate 8.23 by `remainder_823.py` in `cert5_23/`; all were run from the distributed copies. Of the earlier test at horizon 160, items 1 and 4 were recomputed from the distributed copy. The programs of its items 2 and 3 are superseded.
- Certificate 8.25: all 800 tiles have been regenerated with the distributed generator and agree with the record in every field except elapsed time (`te_comp` 3 and `te_hess` 4 for tiles 0 to 437, `te_comp` 6 and `te_hess` 8 for tiles 438 to 799; the later-batch settings are inferred from the matches). A separate script checks the 800 results (`check_g3_full.py`). These reruns use the same program. A second program, in `verification/generators/cert8_25_second/`, covers the whole interval too, with 1,600 pieces of its own and nothing left undecided, in about one hour of processor time. It uses another library (Arb) and other formulas for the probability, the calibration, the profit bound and the search region. The statement, the constants and the reduction to two parameters are taken from the book and were not checked anew.
- Certificate 8.92 (two-account bond, lower bound 0.0073977): the generator and its record are included in `verification/generators/` (computed lower endpoint 0.007399624127, about four minutes, needs mpmath 1.4.1).
- Certificate 2.10 (`hf:cert:poisson`, the hidden-entry constants including `L_inf(1) > 0.611`): program and output in `verification/generators/v370_hidden_poisson/`.
- Enclosures for entry and hidden entry: programs for the ratio bound, the Poisson pool and the disclosure reversal (Theorem DR6 of the book, folder `ch3_dr6/`) are included.
- The sixteen-interval bisection of $\pi_1/\pi_2$, the constants of Remark 2.113 and the two count certificates of Appendix 4E: programs and outputs in `verification/generators/v520_missing_programs/`. They prove what the book states, in exact rational or ball arithmetic with outward rounding, in about 20 seconds together. For the constants and the count certificates the programs of edition `v41.0` are included as well (`v410_delta_statics/`, `v410_count_law/`); the new ones share no code with them and use another method.
- The reproduction programs, except those in `v520_missing_programs/` and `cert8_25_second/`, reuse the numerical routines of the original generators, so they are not independent implementations. They certify numerics. The analytic reductions are proved in the text, and the one for the three-pole lower bound of Certificate 8.22 in "Results kept from the workshop".
- The numerical programs for Law I primitives, the hidden-entry floor, adaptive Law IV and the solved joint budget are in `verification/generators/v360_*` with their saved outputs; those for later sections are in `verification/generators/v370_*`, `v380_*`, `v390_*` and `v400_*`. Apart from Certificate 2.10 they are numerical checks, not interval certificates. They need `numpy`, `scipy` and `mpmath`; some also need a C compiler, and the programs that load `winfilt.c` (in `v400_fc_bifurcation` and `v410_threshold_sign`) need macOS. The compiled filters are not shipped: run `make filters` once before these programs.
- Empirical raw data and extraction pipelines are not distributed.
- Long runs of the compiled programs in `verification/generators/v400_fc_bifurcation/`, repeated on other machines (macOS): `bracket.py`, `bracket2.py`, `confirm.py`, `optimise.py`, `refine.py` and `summarise.py` ran to the end and reproduce the saved output, apart from run times, the order of lines in `bracket2.py`, `confirm.py` and `optimise.py`, and differences in the last digits of a floating-point number in four lines of `optimise.py` (relative size below 1e-15).

Python 3.12 or later, two environments. `verification/requirements.txt` serves every program except those that use `sympy`. For `v410_filter_linear/v1_symbolic.py`, `v410_one_insider/verify_np.py`, `v410_one_insider/verify_np2.py`, `v410_uniqueness/uq_certificates.py`, `v410_uniqueness/uq_rent_certificates.py` (under `verification/generators/`) make a second environment from `verification/requirements-sympy.txt`, because `sympy` 1.14.0 does not accept `mpmath` 1.4.1:

```sh
python3 -m venv .venv && .venv/bin/pip install -r verification/requirements.txt
python3 -m venv .venv-sympy && .venv-sympy/bin/pip install -r verification/requirements-sympy.txt
```

One-command entry points: `make verify-fast`, `make verify-docs`, `make verify-lean`, `make verify-certs`; separately `make verify-mr-radii`, `verify-g1`, `verify-fb4`, `verify-b14`, `verify-g5-inputs`, `verify-cert525-full` and `verify-cert825-second`. Programs of the sections new in `v41.0` are in `verification/generators/v410_*`. GitHub Actions runs the fast checks, the Lean scan and the Lean build on every push ([workflow](../.github/workflows/verify.yml)).

```sh
python3 -B verification/generators/ob_bond/cert_ob_0073977.py
python3 -B proofs/lean/check_g3_800_lean.py
python3 -B verification/validate_claims_registry.py
python3 -B verification/validate_claims_v410.py
python3 -B verification/verify_g5_loc_band_repaired.py --no-write
cd proofs/lean && lake exe cache get && lake build
```
