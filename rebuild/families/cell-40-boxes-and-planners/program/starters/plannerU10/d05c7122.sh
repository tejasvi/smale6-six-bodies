#!/bin/bash
# plannerU10.bin / plannerU11.bin: tree planner for the kits U10 (U4 and the leaves HGMS40.sumX, HGMS40.qmL) and U11 (U9 and the same) = program plnX1 beside this file. Which kit is meant is read from the name of the file (U10: ring off, U11: ring on).
# 1. a kept plan: <key>.gz in the folder $K40PLANS, else plansU10 / plansU11 beside this file; key = first 24 letters of the sha256 of the input line, a bar, all further arguments
# 2. the rule of the text with forced level 26, growth 4, look ahead 2 and the limit of the text
# 3. else the simple search: growth 1, no look ahead, squares forced to level 7 and at most level 10, a box for at most 120, limit 2500
# 4. else growth 12, look ahead 4, forced 6; else the simple search down to level 12 with limit 12000
# K40FIRST=sim: step 3 before step 2. Prints the first finished plan, else the last one of step 3; clock for all steps together K40CLOCK seconds (3000)
# the letter [ (set of filters 28) is written as [bm]; numbers of the leaves of these kits have four letters or more in [ ]
fx() { if command -v perl > /dev/null; then perl -pe 's/(?<![#&\$])\[(?![a-p]{4,}\])/[bm]/g unless /^#/'; else python3 -I -c 'import sys,re
for l in sys.stdin: sys.stdout.write(l if l[0]=="#" else re.sub(r"(?<![#&$])\[(?![a-p]{4,}\])","[bm]",l))'; fi; }
CK=${K40CLOCK:-3000}; me=$(readlink -f "$0"); d=$(dirname "$me"); case "${0##*/}" in *U11*) kn=U11; export K40RING=${K40RING:-1};; *) kn=U10; export K40RING=${K40RING:-0};; esac; export K40SUM=${K40SUM:-1}
a=("$@"); in=$(cat "${a[0]}")
k=$(printf '%s|%s' "$in" "${a[*]:1}" | sha256sum | cut -c1-24); p="${K40PLANS:-$d/plans$kn}/$k.gz"
if [ -s "$p" ] && o=$(gzip -dc "$p" 2>/dev/null) && [ -n "$o" ]; then printf '%s\n' "$o" | fx; exit 0; fi
left() { echo $((SECONDS < CK - 5 ? CK - SECONDS : 1)); }
# file q grow look deepest forced filters sample full dirs spot curve budget depth 1 limit 0 cubic small -> the simple search has 2 more: most living squares, seconds of a box
sim() { printf '%s\n' "$in" | timeout $(left) "$d/plnX1" /dev/stdin "${a[1]}" 1 1 $1 7 7 "${a[7]}" "${a[8]}" "${a[9]}" "${a[10]}" "${a[11]}" 12000 "${a[13]}" "${a[14]}" $2 0 1500 120 "${a[17]}" "${a[18]}"; }
old() { local b=("${a[@]}"); b[0]=/dev/stdin; b[2]=$1; b[3]=$2; b[5]=$3; printf '%s\n' "$in" | timeout $(left) "$d/plnX1" "${b[@]}"; }
bad() { [ -z "$1" ] || printf '%s\n' "$1" | command grep -qE '^(OPEN|CUT|NOCASES)'; }
if [ "${K40FIRST:-sim}" = sim ]; then st=("sim 10 2500" "old 4 2 26"); else st=("old 4 2 26" "sim 10 2500"); fi
o=
for s in "${st[@]}" "old 12 4 6" "sim 12 12000"; do
  p=$($s); if ! bad "$p"; then o=$p; break; fi
  if [ "${s%% *}" = sim ] || [ -z "$o" ]; then o=$p; fi
  # more than 1000 open ends in the simple search: the start has no register on this box, no search helps
  if [ "${s%% *}" = sim ]; then n=$(printf '%s\n' "$p" | command grep -cE '^(OPEN|CUT|NOCASES)'); [ "$n" -ge 1000 ] && break; fi
done
printf '%s\n' "$o" | fx
