#!/bin/bash
# HGM40/chart3.bin: the planner = program hgm7f beside this file; first five settings with a small budget (300 s of forecast each), the cheapest finished plan is printed; if none ends, two settings with the full budget (the kernel checks whatever plan comes)
d=$(dirname "$(readlink -f "$0")"); a=("$@"); best=""; bq=999999999999; first=""
[ "${a[0]}" = inner ] || exec "$d/hgm7f" "$@"
run() { local p q; p=$(timeout $((SECONDS < 295 ? 300 - SECONDS : 1)) "$d/hgm7f" "${a[@]:0:20}" $1 "${a[@]:21:2}" $2 2>/dev/null)
  q=$(printf '%s\n' "$p" | awk '/^# INNER/ {for (i = 1; i <= NF; i++) {if ($i == "closed") c = $(i+1); if ($i == "quiet_ms") q = $(i+1)}} END {if (c == "true") print q}')
  [ -z "$first" ] && first=$p
  if [ -n "$q" ] && [ "$q" -lt "$bq" ]; then best=$p; bq=$q; fi; }
run 300 "6 600 0 0 1"
if [ "$bq" -gt 60000 ]; then run 300 "6 800 1 0 1"; run 300 "6 600 1 7 1"; fi
if [ -z "$best" ]; then run 300 "7 1500 1 7 2"; fi
if [ -z "$best" ]; then run 300 "8 1500 1 0 2"; fi
if [ -z "$best" ]; then run 3000 "6 600 1 7 1"; fi
if [ -z "$best" ]; then run 3000 "8 1500 1 0 2"; fi
printf '%s\n' "${best:-$first}"
