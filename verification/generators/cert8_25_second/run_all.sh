#!/bin/sh
# run_all.sh PYTHON JOBS : the whole interval in 40 parts of width 1/1000, resumable
mkdir -p results
i=0; while [ $i -lt 40 ]; do echo "$i"; i=$((i+1)); done |
  xargs -P "$2" -I{} sh -c 'n=$(printf %02d {}); "$0" cert825_second.py --lo $((180+{}))/1000 --hi $((181+{}))/1000 --out results/part_$n.jsonl >>results/part_$n.log 2>&1' "$1" &&
  "$1" check_output.py results/part_*.jsonl
