# Uniqueness of the trading gap and research without a club

- `verify_joint_mono_comp.py`, `.out`: 49 checks.
- `mp_sstar.py`, `mp_sstar.out`: the benchmark report error in at least 60 digits, with an interval enclosure of the
  sign change of the derivative.
- The other programs and the `results_*.json` files produce the tables.

## Two values of the benchmark report error

Two double-precision computations of the club's optimum at the benchmark (a = 1/4, Sigma = sigma = 1, Delta = 0.1,
nu = 0.5, chi = 0.02, k = 0.1, f = 0.01, N = 4) differed: 0.7531089059 and 0.7531088904. `mp_sstar.py` decides
between them: s* = 0.753108905878465567324224512853372100...

The first value is correct. The second is off by -1.55e-8. There the derivative of the objective is 4.396e-9, against
-6.1e-12 at the rounded first value, and the objective is lower by only 3.4e-17. A derivative-free golden section
search returns the same s* to 30 digits.

The cause of the second value is the optimizer. A bounded Brent search in double precision stops at a step of order
sqrt(machine epsilon) times |s|, about 1e-8, whatever tolerance is requested, and a difference of objective values of
1e-17 is at the level of rounding.
