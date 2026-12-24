#!/bin/sh
# Compile the two cores against an existing Mathlib v4.36.0 build (read only).
# MATHLIB_ROOT is a Lake project that has Mathlib built. Outputs go to ./out.
set -e
cd "$(dirname "$0")"
: "${MATHLIB_ROOT:?set MATHLIB_ROOT}"
LP="$PWD/out"
for d in "$MATHLIB_ROOT"/.lake/packages/*/.lake/build/lib/lean; do LP="$LP:$d"; done
export LEAN_PATH="$LP"
mkdir -p out
for m in ReversePinskerSimplexCore JacobiLotCornerCore; do
  lean "$m.lean" -o "out/$m.olean"
  echo "compiled $m"
done
lean AxiomAudit.lean > axioms.log
echo "audit written to axioms.log"
