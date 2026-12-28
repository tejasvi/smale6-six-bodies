#!/bin/bash
# plannerS9.bin / plannerS4.bin: tree planner with the SIMPLE SEARCH first = program plnS1 beside this file. The kernel checks every plan, so nothing in the kits changes: set K40PLANNER to this file.
# plannerS9.bin: for the texts of kit U9 (leaf of the ring on); plannerS4.bin: for U4 and every kit without that leaf (ring off). Which one is meant is read from the name of the file (a 9 or a 4 before .bin); K40RING=0 / 1 overrules it.
# 1. a kept plan: <key>.gz in the folder $K40PLANS, else plansS4 / plansS9 beside this file; key = first 24 letters of the sha256 of the input line, a bar, all further arguments
# 2. the simple search: growth 1, no look ahead, squares forced to level 7 and at most level 10, a box for at most 120, limit 2500 (seconds of the planner's estimate, about 1 / 20 of that by the clock)
# 3. else the rule before with the limit of the text
# 4. else the simple search down to level 12 with limit 12000
# prints the first finished plan, else the last one of step 2; clock for all steps together K40CLOCK seconds (3000)
# the letter [ (set of filters 28) is written as [bm]
fx() { if command -v perl > /dev/null; then perl -pe 's/(?<![#&\$])\[(?![a-p]{5,}\])/[bm]/g unless /^#/'; else python3 -I -c 'import sys,re
for l in sys.stdin: sys.stdout.write(l if l[0]=="#" else re.sub(r"(?<![#&$])\[(?![a-p]{5,}\])","[bm]",l))'; fi; }
CK=${K40CLOCK:-3000}; me=$(readlink -f "$0"); d=$(dirname "$me"); case "${0##*/}" in *4.bin) kn=4;; *) kn=9;; esac; [ $kn = 4 ] && export K40RING=${K40RING:-0} || export K40RING=${K40RING:-1}
a=("$@"); in=$(cat "${a[0]}")
k=$(printf '%s|%s' "$in" "${a[*]:1}" | sha256sum | cut -c1-24); p="${K40PLANS:-$d/plansS$kn}/$k.gz"
if [ -s "$p" ] && o=$(gzip -dc "$p" 2>/dev/null) && [ -n "$o" ]; then printf '%s\n' "$o" | fx; exit 0; fi
left() { echo $((SECONDS < CK - 5 ? CK - SECONDS : 1)); }
# file q grow look deepest forced filters sample full dirs spot curve budget depth 1 limit 0 cubic small -> the simple search has 2 more: most living squares, seconds of a box
sim() { printf '%s\n' "$in" | timeout $(left) "$d/plnS1" /dev/stdin "${a[1]}" 1 1 $1 7 7 "${a[7]}" "${a[8]}" "${a[9]}" "${a[10]}" "${a[11]}" 12000 "${a[13]}" "${a[14]}" $2 0 1500 120 "${a[17]}" "${a[18]}"; }
old() { local b=("${a[@]}"); b[0]=/dev/stdin; b[2]=$1; b[3]=$2; b[5]=$3; printf '%s\n' "$in" | timeout $(left) "$d/plnS1" "${b[@]}"; }
bad() { [ -z "$1" ] || printf '%s\n' "$1" | command grep -qE '^(OPEN|CUT|NOCASES)'; }
o=$(sim 10 2500)
if bad "$o"; then
  n=$(printf '%s\n' "$o" | command grep -cE '^(OPEN|CUT|NOCASES)')
  # more than 1000 open ends: the start has no register on this box, no search helps
  if [ "$n" -lt 1000 ]; then
    for s in "old 4 2 26" "old 12 4 6" "sim 12 12000"; do p=$($s); if ! bad "$p"; then o=$p; break; fi; done
  fi
fi
printf '%s\n' "$o" | fx
