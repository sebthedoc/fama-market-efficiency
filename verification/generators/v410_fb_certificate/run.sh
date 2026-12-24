#!/bin/sh
# Regenerates all stored outputs.  python-flint 0.9.0 in .venv (python3 -m venv .venv; .venv/bin/pip install python-flint==0.9.0)
set -e
cd "$(dirname "$0")"
clang++ -std=c++17 -O2 -ffp-contract=off -fno-fast-math -Wall -o cert_b cert_b.cpp
OMP_NUM_THREADS=1 .venv/bin/python -u cert_a.py 1 5 0.475783 -4.65556 0.693119 > out_a_k010.txt
OMP_NUM_THREADS=1 .venv/bin/python -u cert_a.py 1 25 0.571980351 -5.1244832 0.797384209 > out_a_k002.txt
./cert_b 1 5 0.4758 -4.656 0.6931 > out_b_k010.txt
./cert_b 1 25 0.572 -5.12 0.797 > out_b_k002.txt
{ clang++ --version | head -2; .venv/bin/python --version; .venv/bin/pip list 2>/dev/null | grep -i flint; uname -sm; } > env.txt
