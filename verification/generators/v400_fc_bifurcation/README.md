# Threshold rules against F_c(k/3): sign change of the gap (Edition v40.0)

Settings: Sigma = sigma_z = 1, k = 1/10. Order of the programs:

1. `optimise.py` (screening, writes `runs_screen.json`, `optima.json`),
2. `confirm.py`, `bracket.py`, `bracket2.py`, `refine.py` (fresh-seed runs, `runs_*.json`),
3. `summarise.py` (all printed numbers: `summary.json`, `summarise.out`).

`scan.py` drives the windowed lattice filter `winfilt.c`; `ref_driver.py` and `latfilt.c` are the fixed-lattice
reference used by `crosscheck.py`. Compile the C files as shared libraries next to the scripts:

    cc -O3 -shared -fPIC -o winfilt.dylib winfilt.c -framework Accelerate
    cc -O3 -shared -fPIC -o latfilt.dylib latfilt.c

`winfilt.c` uses Apple's Accelerate framework, so it and the programs that load it need macOS.

Result: the extrapolated gap changes sign near a = 0.15 to 0.16 (0.156 with statistical s.e. 0.002 from
steps h, 2h, 4h; 0.152 from h/2, h, 2h). Numerical only: no interval certificate, no proof of continuity or
uniqueness of the zero, and the pairs (M, L) at a = 0.13, 0.14, 0.16, 0.17 are interpolated, not optimised.
