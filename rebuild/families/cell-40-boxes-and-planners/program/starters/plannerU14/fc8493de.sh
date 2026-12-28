#!/bin/bash
# plannerU14.bin: tree planner for the kit U14 (U13 and the leaf SCLU.PX.pxL = the theorem MM49TF.dead_pairX, number 40961; prices of the leaves as the kernel has them, four dear leaves joined into one; U13 = U12 with the constants of a box by SCLU.MW.massW, guard 1/2 in the kernel, K40WG/8 in the plan, and halved in the direction of the letter that moves most; U4 and the leaves SCLU.SY.sumY with thirteen tests, HGMS40.qmL; boxes in the hole of the curve pass the kernel) = program plnX16 beside this file. The simple search comes first (K40FIRST=old: the rule of the text first).
# 1. a kept plan: <key>.gz in the folder $K40PLANS, else plansU14 beside this file; key = first 24 letters of the sha256 of the input line, a bar, all further arguments
# 2. the rule of the text with forced level 26, growth 4, look ahead 2 and the limit of the text
# 3. else the simple search: growth 1, no look ahead, squares forced to level 7 and at most level 10, a box for at most 120, limit 2500
# 4. else growth 12, look ahead 4, forced 6; else the simple search down to level 12 with limit 12000
# K40FIRST=sim: step 3 before step 2. Prints the first finished plan, else the last one of step 3; clock for all steps together K40CLOCK seconds (3000)
# the letter [ (set of filters 28) is written as [bm]; numbers of the leaves of these kits have four letters or more in [ ]
fx() { if command -v perl > /dev/null; then perl -pe 's/(?<![#&\$])\[(?![a-p]{4,}\])/[bm]/g unless /^#/'; else python3 -I -c 'import sys,re
for l in sys.stdin: sys.stdout.write(l if l[0]=="#" else re.sub(r"(?<![#&$])\[(?![a-p]{4,}\])","[bm]",l))'; fi; }
CK=${K40CLOCK:-3000}; me=$(readlink -f "$0"); d=$(dirname "$me"); case "${0##*/}" in *) kn=U14; export K40RING=${K40RING:-0};; esac; export K40SUM=3 SCLD=1 K40WG=12 K40TH=1000 K40OU=4 K40OL=2
a=("$@"); in=$(cat "${a[0]}")
k=$(printf '%s|%s' "$in" "${a[*]:1}" | sha256sum | cut -c1-24); p="${K40PLANS:-$d/plans$kn}/$k.gz"
if [ -s "$p" ] && o=$(gzip -dc "$p" 2>/dev/null) && [ -n "$o" ]; then printf '%s\n' "$o" | fx; exit 0; fi
left() { echo $((SECONDS < CK - 5 ? CK - SECONDS : 1)); }
# file q grow look deepest forced filters sample full dirs spot curve budget depth 1 limit 0 cubic small -> the simple search has 2 more: most living squares, seconds of a box
sim() { printf '%s\n' "$in" | timeout $(left) "$d/plnX16" /dev/stdin "${a[1]}" 1 1 $1 7 7 "${a[7]}" "${a[8]}" "${a[9]}" "${a[10]}" "${a[11]}" 12000 "${a[13]}" "${a[14]}" $2 0 1500 120 "${a[17]}" "${a[18]}"; }
old() { local b=("${a[@]}"); b[0]=/dev/stdin; b[2]=$1; b[3]=$2; b[5]=$3; printf '%s\n' "$in" | timeout $(left) "$d/plnX16" "${b[@]}"; }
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
