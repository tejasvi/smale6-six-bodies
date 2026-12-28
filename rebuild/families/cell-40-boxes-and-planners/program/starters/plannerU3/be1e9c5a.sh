#!/bin/bash
# SCLU/plannerU3.bin: tree planner of the united kit U3 = program plnU3 beside this file. First another part rule (squares bound to the size of the mass box: 'forced' 26, growth 4, look ahead 2); when that plan is not finished, once more with 'forced' 6, growth 12, look ahead 4; 900 s by the clock in all; prints the first finished plan, else the first one
d=$(dirname "$(readlink -f "$0")"); a=("$@"); in=$(cat "${a[0]}")
try() { local b=("${a[@]}"); b[0]=/dev/stdin; b[2]=$1; b[3]=$2; b[5]=$3; printf '%s\n' "$in" | timeout $((SECONDS < 895 ? 900 - SECONDS : 1)) "$d/plnU3" "${b[@]}"; }
bad() { [ -z "$1" ] || printf '%s\n' "$1" | command grep -qE '^(OPEN|CUT|NOCASES)'; }
o=$(try 4 2 26)
if bad "$o"; then p=$(try 12 4 6); if ! bad "$p"; then o=$p; elif [ -z "$o" ]; then o=$p; fi; fi
printf '%s\n' "$o"
