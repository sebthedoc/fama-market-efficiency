#!/bin/bash
# bash build.sh LAKE [OUT]: checks the 7 files of AKV in order, each after the files it uses.
# LAKE is the folder proofs/lean of the repository, after `lake exe cache get` there. OUT takes the compiled files (a new temporary folder if left out).
set -e; S=$(cd "$(dirname "$0")" && pwd); L=$(cd "$1" && pwd); O=${2:-$(mktemp -d)}; mkdir -p "$O/AKV"; cd "$L"
for f in Statement Real Example Exist Best Main Reader; do echo "$f"; LEAN_PATH="$O" lake env lean --root="$S" -o "$O/AKV/$f.olean" "$S/AKV/$f.lean"; done
echo "all files pass"
