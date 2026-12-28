#!/bin/bash
# SCLU/plannerU9.bin: tree planner of the kit U9 = program plnU9 beside this file (U4 and the leaf of the ring: |X1^2|, |X2^2| <= 4 eta^2 |X3^2|, |w3| <= 3 eta^3); from another part plannerU4.bin with the cure for the letter [ ; clock 3000 s in place of 900, another number in seconds: K40CLOCK
# 1. a kept plan: the file <key>.gz in the folder $K40PLANS, else plansU9 beside this file; key = first 24 letters of the sha256 of the input line, a bar, all further arguments; printed as it is (the kernel checks every plan)
# 2. else another part rule (squares bound to the size of the mass box: 'forced' 26, growth 4, look ahead 2); when that plan is not finished, once more with 'forced' 6, growth 12, look ahead 4; 3000 s by the clock in all; prints the first finished plan, else the first one
# FIX: the set of filters 28 has the letter '[' (63 + 28), and the commands of U1, U3, U4 read '[' as the beginning of a combined leaf '[..]' (six or more letters a .. p); a bare '[' is written as '[bm]' (28 in base 16 with a .. p), which they read as the set 28; not behind # & $, where '[' is the second letter of another leaf (version 2)
fx() { if command -v perl > /dev/null; then perl -pe 's/(?<![#&\$])\[(?![a-p]{5,}\])/[bm]/g unless /^#/'; else python3 -I -c 'import sys,re
for l in sys.stdin: sys.stdout.write(l if l[0]=="#" else re.sub(r"(?<![#&$])\[(?![a-p]{5,}\])","[bm]",l))'; fi; }
CK=${K40CLOCK:-3000}; d=$(dirname "$(readlink -f "$0")"); a=("$@"); in=$(cat "${a[0]}")
k=$(printf '%s|%s' "$in" "${a[*]:1}" | sha256sum | cut -c1-24); p="${K40PLANS:-$d/plansU9}/$k.gz"
if [ -s "$p" ] && o=$(gzip -dc "$p" 2>/dev/null) && [ -n "$o" ]; then printf '%s\n' "$o" | fx; exit 0; fi
try() { local b=("${a[@]}"); b[0]=/dev/stdin; b[2]=$1; b[3]=$2; b[5]=$3; printf '%s\n' "$in" | timeout $((SECONDS < CK - 5 ? CK - SECONDS : 1)) "$d/plnU9" "${b[@]}"; }
bad() { [ -z "$1" ] || printf '%s\n' "$1" | command grep -qE '^(OPEN|CUT|NOCASES)'; }
o=$(try 4 2 26)
if bad "$o"; then p=$(try 12 4 6); if ! bad "$p"; then o=$p; elif [ -z "$o" ]; then o=$p; fi; fi
printf '%s\n' "$o" | fx
