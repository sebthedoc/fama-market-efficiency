# Threshold rules and the cube constant

The two filters are compiled by hand, in this directory:

    cc -O3 -shared -fPIC -o winfilt.dylib winfilt.c -framework Accelerate
    cc -O3 -shared -fPIC -o cu_filter.dylib cu_filter.c

`winfilt.c` (used by `scan.py` and `runs_large_a.py`) uses Apple's Accelerate framework and needs macOS.
`cu_filter.c` is used by `cu_numerics.py`, which is run from this directory: `python3 cu_numerics.py OUT u:M:h:T:c ...`.

The simulations are in floating point. None of them is an interval certificate.
