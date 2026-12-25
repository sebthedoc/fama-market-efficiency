# A second program for Certificate 8.25

**Result.** The second program confirms the statement on the whole interval [9/50, 11/50]. It covers the interval with 1,600
pieces of width 1/40000, without gaps or overlaps, and leaves no cell undecided. The run took 57 minutes of processor time
(11.5 minutes with 14 processes). It does not contradict the old record anywhere.

## What was computed, and from what statement

`STATEMENT.md` gives the inequality in full. It was written from the text: Certificate 8.25, Assumption `vt:st:4`, the benchmark
values, and the appendix with Theorem `rq:thm:criterion`. In short, for every v in [9/50, 11/50]:

- the saddle system `rq:eq:saddle` has a solution with rho > 0, and B > 0, l/v < T, G_L < 0;
- the net gain D(L, I) is 0 at the recommended strategy and negative at every other point of the region A.

With the reduction proved in the appendix, this says that no other stationary causal linear deviation with invisible order flow
has a nonnegative net gain. The scope is that of the certificate and no wider.

The formulation section of `STATEMENT.md` was revised once. The first version of the program used other variables, in which the
bounds were far too wide to decide anything.

## How

- **Arithmetic:** ball arithmetic of Arb (FLINT 3.6.0, python-flint 0.9.0), 80 bits, outward rounding. Floating point only
  chooses points and cell sizes.
- **Probability of the sanction:** its first and second derivatives are closed expressions in Bessel functions (derived here). An
  integral is needed only at single points, where Arb's rigorous integration is used with an explicit bound for the tail.
- **Calibration:** zero gradient of D, by an interval Newton step for all v of a piece. `STATEMENT.md` shows that this is
  equivalent to the saddle system of the text.
- **Profit:** bounded by tangent planes, because it is concave on A. The same concavity excludes everything outside a rectangle, so
  Lemma `rq:lem:range` is not used.
- **Dependence on v:** cells move with the recommended strategy, and the mean value theorem in v is used.
- **Near the recommended strategy:** negative definite Hessian on the square of half-width 1/500 (the old program: 0.0015).

## What is independent and what is not

| Independent | Not independent |
|---|---|
| Program, written without reading the numerical routines of the old one | The statement and the reduction of the class to two parameters (appendix `rq:ch`), taken from the text |
| Library: Arb, where the old program imports mpmath | The benchmark constants |
| Formulas for the probability, calibration, profit bound, search region, cells and pieces | The concavity of the profit, whose argument is in the text (after Certificate 8.24) |
| Cover of the interval: 1,600 pieces, own cells | Both programs were written by AI systems; no human has checked this one |

Seen of the old program before the run: file names, line counts, import lines, and what the text and `verification/README.md` say about it.
Its result file was looked at for the format, and a few of its calibration values were compared with a floating-point trial
before the program was written. After the run, a search for its value of T showed one line of its description.

## Results by part of the interval

"Largest bound of D" is the largest upper bound over the cells excluded by the bound of D itself. It depends on how the cells are
cut and is not a margin of the theorem, so the old and new numbers need not agree. Both must be negative. "Hessian" is the largest
upper bound of the larger eigenvalue on the square.

| v | pieces | cells | largest bound of D | same, old record | Hessian | processor s | same, old record |
|---|---|---|---|---|---|---|---|
| 0.180 to 0.185 | 200 | 119,948 | -1.94e-07 | -1.28e-09 | -23 | 492 | 7,382 |
| 0.185 to 0.190 | 200 | 110,915 | -1.59e-07 | -2.53e-10 | -13 | 451 | 8,644 |
| 0.190 to 0.195 | 200 | 106,621 | -5.57e-09 | -2.15e-11 | -6.2 | 430 | 18,050 |
| 0.195 to 0.200 | 200 | 103,616 | -1.94e-06 | -3.57e-10 | -1.2 | 415 | 20,306 |
| 0.200 to 0.205 | 200 | 102,653 | -1.31e-07 | -1.57e-09 | -0.0017 | 414 | 32,605 |
| 0.205 to 0.210 | 200 | 101,168 | -4.22e-08 | -5.52e-10 | -0.004 | 406 | 40,981 |
| 0.210 to 0.215 | 200 | 101,374 | -7.38e-09 | -1.01e-09 | -0.00063 | 407 | 46,673 |
| 0.215 to 0.220 | 200 | 102,442 | -3.99e-09 | -1.95e-10 | -0.0014 | 412 | 52,157 |
| all | 1600 | 848,737 | -3.99e-09 | -2.15e-11 | -0.00063 | 3,426 | 226,798 |

The old times are those stored in its record (63 hours in all); its later rerun took about 39 hours. How much of the difference comes
from the formulation and how much from the library was not measured.

## Tests of the program (`validation.out`)

- The probability at 8 points agrees with two other integrals (relative difference below 1e-14).
- The calibration solves the saddle system in the text's own form at the 9 points tested (3 pieces, 3 values of v in each).
- At 432 random points in 72 cells, D and the profit computed from the text's formulas lie below the bounds. No failure.
- Three false claims were rejected at each of 3 values of v: a sanction 3 per cent too small, and alpha too large by 0.1 and by 0.01.

At first the control "alpha 0.01 too large" was not rejected. The control was wrong: with that error D is positive only
within about 2e-4 of the recommended strategy, inside the square that the cells leave out, where the Newton step is what guards
the claim. The control now uses a smaller square.

## Comparison with the old record, made after the run (`compare_old.out`)

At the middle of each of the 800 old tiles, alpha and kappa agree with the recorded values within 1.4e-16 and 1.4e-14, and
their derivatives in v within a relative 6e-10. The Hessian at the recommended strategy satisfies the three recorded Hessian bounds,
and that strategy lies in the recorded rectangle, on all 800 tiles.

## Remarks on the statement

1. T is printed as 7.50667866457336. The program covers every T within 5e-15 of it. The old program's description defines T by
   T = l(v0)/sqrt(2 k v0) with v0 the lower root of J = f; that value is 7.506678664573357213 (computed to 40 digits, not an
   enclosure) and lies in the interval.
2. Remark `rq:rem:25` leaves a gap of relative size about 1e-48 in the test of the cells of type 2. This program does not have
   that gap: on every cell it shows that the profit bound or D itself is strictly negative.

## What is left

- The reduction in the appendix was used, not checked anew. Only the equivalence in point 2 of `STATEMENT.md` and the replacement of
  Lemma `rq:lem:range` were derived here.
- The result rests on the correctness of Arb and python-flint and of this program.

## Run it again

In this directory; `make verify-cert825-second JOBS=6` in the root does the whole run in a copy under `build/`.

    python3.12 -m venv .venv && .venv/bin/pip install -r requirements.txt
    sh run_all.sh .venv/bin/python 14        # resumable; ends with check_output.py
    sh val.sh .venv/bin/python               # the tests
    .venv/bin/python compare_old.py ../../g3_800_canonical_tiles.jsonl 0 1

Files: `cert825_second.py` (the program), `STATEMENT.md`, `results/` (one line per piece), `check_output.py`, `validate.py`, `val.sh`,
`compare_old.py`, `run_all.sh`, and the outputs `*.out`. The first program is in [`cert5_25`](../cert5_25/). The record of this run is in the [ledger](../../ledger/README.md) under `vt:st:25`.
