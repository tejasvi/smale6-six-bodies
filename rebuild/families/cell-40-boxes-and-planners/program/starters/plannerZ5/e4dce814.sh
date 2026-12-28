#!/bin/bash
# K40SY/plannerZ5.bin: planner of kit Z5 (leaf of the centre also for (-,+), (-,-)): a kept plan of plansZ5 if there is one for this box, start, solution, spot and curve; else plnZ5 with growth 12, look ahead 4, first squares 6, and when that plan is not finished once more with 4 / 2 and 26; 900 s by the clock in all; prints the first finished plan, else the first one
# the letter '[' alone (filter set 28) is written as [bm], because the reader of the commands takes '[' as the start of a number
fx() { if command -v perl > /dev/null; then perl -pe 's/(?<![#&\$])\[(?![a-p]{5,}\])/[bm]/g unless /^#/'; else python3 -I -c 'import sys,re
for l in sys.stdin: sys.stdout.write(l if l[0]=="#" else re.sub(r"(?<![#&$])\[(?![a-p]{5,}\])","[bm]",l))'; fi; }
d=$(dirname "$(readlink -f "$0")"); a=("$@"); in=$(cat "${a[0]}")
key=$(printf '%s\n' "$in" | awk 'NR == 1 {print $2 "_" $3 "_" $4 "_" $5 "_" $6 "_" $7 "_" $8 "_f" $9}')_q${a[1]}_e${a[10]}_c${a[11]}
if [ -s "$d/plansZ5/$key.txt" ]; then fx < "$d/plansZ5/$key.txt"; exit 0; fi
try() { local b=("${a[@]}"); b[0]=/dev/stdin; b[2]=$1; b[3]=$2; b[5]=$3; printf '%s\n' "$in" | timeout $((SECONDS < 895 ? 900 - SECONDS : 1)) "$d/plnZ5" "${b[@]}"; }
bad() { [ -z "$1" ] || printf '%s\n' "$1" | command grep -qE '^(OPEN|CUT|NOCASES)'; }
o=$(try 12 4 6)
if bad "$o"; then p=$(try 4 2 26); if ! bad "$p"; then o=$p; elif [ -z "$o" ]; then o=$p; fi; fi
printf '%s\n' "$o" | fx
