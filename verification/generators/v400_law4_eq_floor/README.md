# Equilibrium under capacity on demand, and memoryless rules (Edition v40.0)

- `verify_law4_eq_floor.py`: closed forms of the section, centred deviations against three price rules,
  the positive-payoff strategy against five price rules, the scan of memoryless rules in the exact lattice
  filter (cached in `scan.json`, 89 runs; `--rerun` recomputes it), the inequalities of the section on every
  resolved run, the flux identity, and the constant-impact closure.
- `memfilt.c`, `memfilt.py`: the lattice filter. The shared library is compiled on first use; build it once
  (`python3 -c "import memfilt; memfilt.build()"`) before a parallel run. The command it runs is
  `cc -O3 -march=native -shared -fPIC -o memfilt.dylib memfilt.c`.
- `verify_law4_eq_floor.out`: stored output (44 checks, 0 failures).

The check of the co-movement rate bound inserts the measured surplus and the measured ratios; the ratio
`eta` is the residual of the Tanaka identity and is not measured separately, so that check is a
consistency check and not an independent test. All numbers are floating-point simulation or lattice
computation for discrete-time models; none is an interval certificate.
