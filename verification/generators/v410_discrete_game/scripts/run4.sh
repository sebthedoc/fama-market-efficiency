#!/bin/bash
# h N vk NL NY tag
[ -x ./ts4 ] || { echo "ts4 is missing; in this directory run: clang -O3 -ffast-math -o ts4 ts4.c -lm" >&2; exit 1; }
perl -e 'alarm 500; exec @ARGV' ./ts4 $1 $2 $3 $4 $5 out/fin_h$1_$6.txt > out/F$1_$6.txt 2>&1
