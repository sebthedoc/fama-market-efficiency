# The hard threshold rule at a = 0.15: a second computation (edition v52.0)

Settings: Sigma = sigma_z = 1, k = 1/10, lambda = 0.015 (a = 10 lambda = 0.15). All values are gaps times 100,000.

The lattice computation in `../v400_fc_bifurcation` left the sign of the gap at a = 0.15 open. This program was written separately, with a spectral filter in place of the lattice. It finds a small negative gap for the two rules that it tested: -5.3 for the best pair that it found, (M, L) = (15.416, 1.3582), and -5.5 for (15.23, 1.354), which the notes here call "the D3 rule". This is a numerical finding for these rules and no proof. The table with every check is in `RESULT.md`.

What to know before using it:

- The design was fixed in `DESIGN3.md` before the runs that count, but not blind: earlier runs had already given about -5 to -6.
- The extrapolation in the step carries the result: the values run from -648 at the step 0.004 to -74 at the step 0.0005.
- The systematic differences add up to 3.7 in absolute value. Each is itself uncertain by 0.3 to 0.5, so this is no bound.

How to run it: `sh build5.sh` builds the filters from `filt5.c` and `filt5_dbl.c` (it needs clang), `python3 run3.py` makes the runs (many hours; it reads the processor load with the macOS program `top`), and `python3 result3.py` writes `RESULT.md`. The raw records, about 840 MB, are not here; the programs make them again. `STATUS.md`, `DESIGN.md`, the earlier filters and `out/` are the working notes, programs and logs of the steps before.
