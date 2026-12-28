#!/bin/bash
# HGMV40/chartV1.bin: planner of the FIRST chart with the leaves of kit U2 = another part program hgmU4 beside this file, on the letters of larger boxes; up to three settings inside 420 s by the clock, the first finished plan of the cheap setting, else the cheapest (the kernel checks whatever plan comes); depth 20, for boxes with a small third letter 26
d=$(dirname "$(readlink -f "$0")"); a=("$@"); best=""; bq=999999999999; first=""; T=420
[ "${a[0]}" = inner ] || exec "$d/hgmU4" "$@"
dp=20; [ "${a[12]:-0}" -ge 17 ] && dp=26
run() { local p q; p=$(timeout $((SECONDS < T - 5 ? T - SECONDS : 1)) "$d/hgmU4" "${a[@]:0:20}" $1 $dp "${a[22]}" $2 $3 2>/dev/null)
  q=$(printf '%s\n' "$p" | awk '/^# INNER/ {for (i = 1; i <= NF; i++) {if ($i == "closed") c = $(i+1); if ($i == "quiet_ms") q = $(i+1)}} END {if (c == "true") print q}')
  [ -z "$first" ] && first=$p
  if [ -n "$q" ] && [ "$q" -lt "$bq" ]; then best=$p; bq=$q; fi; }
run 300 "6 600 0 0 2" "1 4"
if [ -z "$best" ]; then run 300 "8 600 0 0 2" "1 4"; fi
if [ -z "$best" ]; then run 600 "7 1500 1 7 2" "1 4"; fi
printf '%s\n' "${best:-$first}"
