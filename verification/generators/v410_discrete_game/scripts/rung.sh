#!/bin/bash
# args: h N nv ny tol
[ -x ./gauss ] || { echo "gauss is missing; in this directory run: clang -O3 -ffast-math -o gauss gauss.c -lm" >&2; exit 1; }
/usr/bin/time -p perl -e 'alarm 110; exec @ARGV' ./gauss $1 $2 0.4472135955 $3 $4 $5 > out/G_$1_$2_$3_$4.txt 2>&1
