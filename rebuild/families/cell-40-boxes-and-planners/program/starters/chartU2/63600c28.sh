#!/bin/bash
# SCLU/chartU2.bin, second form: pair planner of the united kit U2 = program hgpU2b beside this file (build hgpU7), letters of larger boxes. Tries both rules for halving a box with too many living squares (SCLR 0, 1), then a higher limit; a box that is cut everywhere gets the large budget. 2,700 s by the clock in all; the cheapest finished plan comes out (the kernel checks whatever plan comes)
d=$(dirname "$(readlink -f "$0")"); a=("$@"); best=""; bq=999999999; first=""
[ "${a[0]}" = inner ] || exec "$d/hgpU2b" "$@"
# run RULE BUDGET(quiet s) SETTINGS DEPTH
run() { local p q b=$2; [ -n "$best" ] && [ $((bq / 1000 + 1)) -lt "$b" ] && b=$((bq / 1000 + 1)); p=$(SCLR=$1 timeout $((SECONDS < 2695 ? 2700 - SECONDS : 1)) "$d/hgpU2b" "${a[@]:0:20}" $b $4 "${a[22]}" $3 1 4 2>/dev/null)
  q=$(printf '%s\n' "$p" | awk '/^# INNER/ {for (i = 1; i <= NF; i++) {if ($i == "closed") c = $(i+1); if ($i == "quiet_ms") q = $(i+1)}} END {if (c == "true") print q}')
  [ -z "$first" ] && first=$p
  if [ -n "$q" ] && [ "$q" -lt "$bq" ]; then best=$p; bq=$q; fi; }
run 0 300 "6 600 0 0 2" 20
if [ "$bq" -gt 40000 ]; then run 1 300 "6 600 0 0 2" 20; fi
if [ "$bq" -gt 120000 ]; then run 0 300 "6 1500 0 0 2" 20; fi
if [ -z "$best" ]; then run 0 1200 "6 1500 0 0 2" 26; fi
if [ -z "$best" ]; then run 1 1200 "6 1500 0 0 2" 26; fi
if [ -z "$best" ]; then run 0 3000 "8 1500 0 0 2" 28; fi
printf '%s\n' "${best:-$first}"
