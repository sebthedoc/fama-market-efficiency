# Three computed steps of the book, by programs of their own

The second program for Certificate 8.25 is in a folder of its own, [`cert8_25_second`](../cert8_25_second/README.md).

| Program | What it proves | Place in the book | Time |
|---|---|---|---|
| `ratio_bisection.py` | the sixteen-interval bisection of pi_1/pi_2, the single crossing of pi_dev and pi_2, the printed values for one incumbent | Section "Analytic boundary cases" (`sec:law3-boundary`), `04_law3_strategic_and_disclosure__06.tex` | under 1 s |
| `constant_orderings.py` | the six enclosures and the six orderings of the threshold constants, and the closed form of D_rate | Remark 2.113 (`cs:rem:constants`), `app_delta_cs.tex` | under 1 s |
| `count_circle_suffix.py` | the half-plane conditions on the unit circle for all words with runs of at most 25 plus signs | Appendix 4E, `cb:cert:circle`, `app_complements_b__03.tex` | about 10 s |
| `count_witness_roots.py` | 6 roots inside and 74 outside for the word with N = 81; the 26 words with one run and the 676 with two; all 510 words with N <= 9 | Appendix 4E, `cb:cert:witness` | about 10 s |

Each program prints PASS or FAIL for each claim and ends with exit code 1 if one fails. The `.out` files are the saved outputs.
Run them in this directory, for example `python3 -B ratio_bisection.py`, with the packages of `verification/requirements.txt`
(python-flint 0.9.0; the circle program also numpy). One core is enough.

What is rigorous: every inequality is decided in ball arithmetic with outward rounding (python-flint); the printed
bisection is done in exact rational arithmetic. In `count_circle_suffix.py` the discs are proposed in floating point, and the
ball pass then proves them; a bad proposal can only leave an arc without proof.

What is taken from the text: the root lemma and the formula for the logarithmic derivative (`ratio_bisection.py`); that
pi_2 has one peak and f_n is monotone (`constant_orderings.py`); the equation of the roots u_n and the
recursion for tau_n and S_n (the two count programs).

Relation to the older programs. `v410_delta_statics` and `v410_count_law` treat the last three rows already. The programs
here were written from the text of the book, without reading the source of those; they share no code with them
and go another way:

- constants: the variable is r and not 1/r, and the peak is also enclosed without a derivative;
- circle: the states are suffixes of the block history, not cells of a grid in u, and images are bounded by the mean value theorem. So the
  number of arcs (75) and of steps (567,375) is not comparable with the 89 arcs and 69,605 updates in the book;
- witness: every root is enclosed in a disc of its own, instead of the Schur-Cohn recursion.

`ratio_bisection.py` is the first program for its step. It also shows that nu Delta* = 0.33837041337611069178...: the
printed 0.3383704133761107 is this number rounded to 16 decimals.
