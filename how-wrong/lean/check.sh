#!/bin/sh
# Build everything and print the axioms. Exit 0 only if the build succeeds, the sources hold no
# sorry/admit/axiom/native_decide and no theorem uses more than the three standard axioms.
set -e
cd "$(dirname "$0")"
[ -d .lake/packages/mathlib ] || lake exe cache get
lake build
out=$(lake env lean AxiomCheck.lean)
printf '%s\n' "$out"
if grep -nwE 'sorry|admit|native_decide|^axiom' Teesi/*.lean Fama/*.lean Crowd/*.lean; then
  echo 'FAIL: forbidden word in sources'; exit 1; fi
bad=$(printf '%s\n' "$out" | tr '\n' ' ' | grep -oE '\[[^]]*\]' | tr -d '[]' | tr ',' '\n' \
  | tr -d ' ' | grep -vxE 'propext|Classical.choice|Quot.sound' || true)
[ -z "$bad" ] || { echo "FAIL: $bad"; exit 1; }
echo "OK: $(grep -c '^#print' AxiomCheck.lean) theorems, standard axioms only"
