#!/bin/bash
# HGMV40/chartV1.bin, second form: planner of the FIRST chart with the leaves of kit U2 = another part program hgmU4 beside this file; a box that is cut everywhere gets the large budget and depth 26; 2,700 s by the clock in all; the cheapest finished plan comes out (the kernel checks whatever plan comes)
d=$(dirname "$(readlink -f "$0")"); a=("$@"); best=""; bq=999999999; first=""
[ "${a[0]}" = inner ] || exec "$d/hgmU4" "$@"
run() { local p q b=$1; [ -n "$best" ] && [ $((bq / 1000 + 1)) -lt "$b" ] && b=$((bq / 1000 + 1)); p=$(timeout $((SECONDS < 2695 ? 2700 - SECONDS : 1)) "$d/hgmU4" "${a[@]:0:20}" $b $3 "${a[22]}" $2 1 4 2>/dev/null)
  q=$(printf '%s\n' "$p" | awk '/^# INNER/ {for (i = 1; i <= NF; i++) {if ($i == "closed") c = $(i+1); if ($i == "quiet_ms") q = $(i+1)}} END {if (c == "true") print q}')
  [ -z "$first" ] && first=$p
  if [ -n "$q" ] && [ "$q" -lt "$bq" ]; then best=$p; bq=$q; fi; }
run 300 "6 600 0 0 2" 20
if [ "$bq" -gt 90000 ]; then run 300 "6 1500 0 0 2" 20; fi
if [ -z "$best" ]; then run 300 "8 1500 0 0 2" 20; fi
if [ -z "$best" ]; then run 1200 "6 1500 0 0 2" 26; fi
if [ -z "$best" ]; then run 3000 "8 1500 0 0 2" 28; fi
printf '%s\n' "${best:-$first}"
