#!/bin/bash
# bash build.sh LAKE [OUT]: checks the 21 files of MV in order, each after the files it uses, and then Existence.lean.
# LAKE is the folder proofs/lean of the repository, after `lake exe cache get` there. OUT takes the compiled files (a new temporary folder if left out).
set -e; S=$(cd "$(dirname "$0")" && pwd); L=$(cd "$1" && pwd); O=${2:-$(mktemp -d)}; mkdir -p "$O/MV"; cd "$L"
for f in MV/T2Eq MV/T2Fun MV/T2Mono MV/T2Gap MV/T2G MV/T2Red MV/T2Red2 MV/T2Range MV/T2 MV/T3NoneChain MV/T3NoneStep MV/T3None MV/T3TwoLift MV/T3TwoCont MV/T3TwoNum MV/T3Two MV/TAllTwoPsi MV/TAllTwoLift MV/TAllTwoChain MV/TAllTwoEst MV/TAllTwo Existence; do echo "$f"; LEAN_PATH="$O" lake env lean --root="$S" -o "$O/$f.olean" "$S/$f.lean"; done
echo "all files pass"
