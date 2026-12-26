#!/bin/bash
# rebuild.sh PACKAGES : compile all files here from nothing without lake, two at a time.
# PACKAGES = directory with the built Mathlib v4.36.0 and its dependencies (.lake/packages).
# With a network connection, `lake exe cache get && lake build` does the same.
cd "$(dirname "$0")" || exit 1
PK=${1:?give the packages directory}
[ ! -e out ] || { echo "out exists: use a fresh copy"; exit 1; }
mkdir -p out/TSU out/TSUM
LP=$PWD/out
for d in "$PK"/*; do LP=$LP:$d/.lake/build/lib/lean; done
export LEAN_PATH=$LP
export LEANBIN=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean
python3 mk.py > out/Makefile
make -j2 -f out/Makefile all || exit 1
cat out/TSU/Main.log out/TSU/Min.log
grep -nE '\bsorry\b|^axiom|native_decide' TSU/*.lean TSUM/*.lean || echo "no sorry, axiom or native_decide in the sources"
