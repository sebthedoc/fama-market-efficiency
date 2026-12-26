#!/bin/bash
# bash build.sh LAKE [OUT]: checks the 12 files of XW and the 15 of KX in order, each after the files it uses. The last lines name the axioms of the final theorems.
# LAKE is the folder proofs/lean of the repository, after `lake exe cache get` there. OUT takes the compiled files (a new temporary folder if left out).
set -e; S=$(cd "$(dirname "$0")" && pwd); L=$(cd "$1" && pwd); O=${2:-$(mktemp -d)}; mkdir -p "$O/XW" "$O/KX"; cd "$L"
for f in XW/Statement XW/Calc XW/Identities XW/PrintClass XW/LawTrunc XW/Step2 XW/LawPhi XW/Step3 XW/Law XW/LawFinal XW/LawMain XW/Reader KX/Statement KX/Gen KX/Step3Core KX/Energy KX/Law KX/Step3Max KX/LawPhi KX/Print KX/Step3 KX/Join KX/Main KX/One KX/Wide KX/WideStep2 KX/WideMain; do echo "$f"; LEAN_PATH="$O" lake env lean --root="$S" -o "$O/$f.olean" "$S/$f.lean"; done
echo "all files pass"
