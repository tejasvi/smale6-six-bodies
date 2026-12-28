#!/bin/bash
# SCLU/chartU1.bin: pair planner of the united kit U1 = program hgpU1 beside this file, on the letters of larger boxes; up to three settings inside 300 s by the clock, the cheapest finished plan (the kernel checks whatever plan comes)
d=$(dirname "$(readlink -f "$0")"); a=("$@"); best=""; bq=999999999999; first=""
[ "${a[0]}" = inner ] || exec "$d/hgpU1" "$@"
run() { local p q; p=$(timeout $((SECONDS < 295 ? 300 - SECONDS : 1)) "$d/hgpU1" "${a[@]:0:20}" $1 $4 "${a[22]}" $2 $3 2>/dev/null)
  q=$(printf '%s\n' "$p" | awk '/^# INNER/ {for (i = 1; i <= NF; i++) {if ($i == "closed") c = $(i+1); if ($i == "quiet_ms") q = $(i+1)}} END {if (c == "true") print q}')
  [ -z "$first" ] && first=$p
  if [ -n "$q" ] && [ "$q" -lt "$bq" ]; then best=$p; bq=$q; fi; }
run 300 "6 600 0 0 2" "1 4" 20
if [ -z "$best" ]; then run 300 "8 600 0 0 2" "1 4" 20; fi
if [ -z "$best" ]; then run 600 "7 1500 1 7 2" "1 4" 20; fi
printf '%s\n' "${best:-$first}"
