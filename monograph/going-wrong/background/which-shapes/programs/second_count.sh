cc -O2 -o /tmp/own_shapes second_count.c -lm
P=.
PYTHONDONTWRITEBYTECODE=1 python3 draw.py $P 5 /tmp/d5.txt; PYTHONDONTWRITEBYTECODE=1 python3 draw.py $P 77 /tmp/d77.txt
r(){ n="$1"; f=$2; shift 2; echo "$n: $(/tmp/own_shapes /tmp/$f "$@")" > "/tmp/os_$(echo $n|tr ' /' '__')"; }
rm -f /tmp/os_*
r "01 nothing" d5.txt .004 0 1 0 1 0 0 0 0 & r "02 half leave" d5.txt .004 .5 .05 0 1 0 0 0 0 & r "03 90 leave" d5.txt .004 .9 .05 0 1 0 0 0 0 & r "04 99 leave" d5.txt .004 .99 .05 0 1 0 0 0 0 & wait
r "05 90 over half a year" d5.txt .004 .9 .05 .5 1 0 0 0 0 & r "06 99 and last" d5.txt .004 .99 .05 0 .1 0 0 0 0 & r "07 call" d5.txt .004 0 .05 0 1 .98 0 0 0 & r "08 call and last" d5.txt .004 0 .05 0 .1 .98 0 0 0 & wait
r "09 call over 3 months" d5.txt .004 0 .05 0 1 .98 .25 0 0 & r "10 call over 3 months and last" d5.txt .004 0 .05 0 .1 .98 .25 0 0 & r "11 no loans 99" d5.txt .004 .99 .05 0 1 0 0 1 0 & r "12 no loans half" d5.txt .004 .5 .05 0 1 0 0 1 0 & wait
r "13 no loans half nobody won after" d5.txt .004 .5 .05 0 1 0 0 1 1 & r "14 half nobody won after" d5.txt .004 .5 .05 0 1 0 0 0 1 & r "15 90 nobody won after" d5.txt .004 .9 .05 0 1 0 0 0 1 & r "16 other draw nothing" d77.txt .004 0 1 0 1 0 0 0 0 & wait
r "17 other draw 99" d77.txt .004 .99 .05 0 1 0 0 0 0 & r "18 other draw half" d77.txt .004 .5 .05 0 1 0 0 0 0 & r "19 half step 99" d5.txt .002 .99 .05 0 1 0 0 0 0 & r "20 half step nothing" d5.txt .002 0 1 0 1 0 0 0 0 & wait
cat /tmp/os_*
