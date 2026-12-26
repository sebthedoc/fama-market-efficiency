#!/bin/bash
# bash build.sh LAKE [OUT]: checks the 27 files of KV in order, each after the files it uses.
# LAKE is the folder proofs/lean of the repository, after `lake exe cache get` there. OUT takes the compiled files (a new temporary folder if left out).
set -e; S=$(cd "$(dirname "$0")" && pwd); L=$(cd "$1" && pwd); O=${2:-$(mktemp -d)}; mkdir -p "$O/KV"; cd "$L"
for f in Calc ExistX1 LinODE Statement TwoPoint Interface WCoef Dictionary Dictionary2 ExistW1 ExistWU ExistX2 ExistX3 ExistX4 ExistX5 NotMono1 NotMono2 NotMono3 Rates Ends ExistWL ExistWT ADecreasing Bounds ExistW2 Main FPrime; do echo "$f"; LEAN_PATH="$O" lake env lean --root="$S" -o "$O/KV/$f.olean" "$S/KV/$f.lean"; done
echo "all files pass"
