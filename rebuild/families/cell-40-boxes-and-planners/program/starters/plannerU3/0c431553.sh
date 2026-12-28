#!/bin/bash
# SCLU/plannerU3.bin: tree planner of the united kit U3 = program plnU3 beside this file. First another part rule (squares bound to the size of the mass box: 'forced' 26, growth 4, look ahead 2); when that plan is not finished, once more with 'forced' 6, growth 12, look ahead 4; 900 s by the clock in all; prints the first finished plan, else the first one
# another part, : clock 2,400 s instead of 900 s (on starved machines 900 s by the clock were 200 s of processor: 4,400 pieces of the tree ended open for that reason alone)
# FIX: the set of filters 28 has the letter '[' (63 + 28), and the commands of U1, U3, U4 read '[' as the beginning of a combined leaf '[..]' (six or more letters a .. p); a bare '[' is written as '[bm]' (28 in base 16 with a .. p), which they read as the set 28; not behind # & $, where '[' is the second letter of another leaf (version 2)
fx() { if command -v perl > /dev/null; then perl -pe 's/(?<![#&\$])\[(?![a-p]{5,}\])/[bm]/g unless /^#/'; else python3 -I -c 'import sys,re
for l in sys.stdin: sys.stdout.write(l if l[0]=="#" else re.sub(r"(?<![#&$])\[(?![a-p]{5,}\])","[bm]",l))'; fi; }
d=$(dirname "$(readlink -f "$0")"); a=("$@"); in=$(cat "${a[0]}")
try() { local b=("${a[@]}"); b[0]=/dev/stdin; b[2]=$1; b[3]=$2; b[5]=$3; printf '%s\n' "$in" | timeout $((SECONDS < 2395 ? 2400 - SECONDS : 1)) "$d/plnU3" "${b[@]}"; }
bad() { [ -z "$1" ] || printf '%s\n' "$1" | command grep -qE '^(OPEN|CUT|NOCASES)'; }
o=$(try 4 2 26)
if bad "$o"; then p=$(try 12 4 6); if ! bad "$p"; then o=$p; elif [ -z "$o" ]; then o=$p; fi; fi
printf '%s\n' "$o" | fx
