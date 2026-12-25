#!/bin/sh
# val.sh PYTHON : all validation stages, in parallel
printf '%s\n' "7 9/50 1" "7 9/50 2" "7 9/50 3" "7 9/50 4" "8 19/100 3" "9 1/5 1" "9 1/5 2" "9 1/5 3" "9 1/5 4" "10 21/100 3" \
  "11 2199/10000 2" "11 2199/10000 3" "11 2199/10000 4" "12 1/5 3" |
  xargs -P 14 -L1 sh -c 'perl -e "alarm 90; exec @ARGV" "$0" -u validate.py "$1" "$2" "$3" 2>&1 | tail -8 | sed "s#^#[$1 $2 $3] #"' "$1"
