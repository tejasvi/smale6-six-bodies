#!/bin/bash
# HGMN40/chartn.bin: the planner = another part program hgpN3 beside this file (my pair planner on the leaf library of kit v13 / near3 with the fold test for constants of any size; letters of larger boxes); the cheapest finished plan of at most four settings (the kernel checks whatever plan comes). One limit of 300 s for the whole box
d=$(dirname "$(readlink -f "$0")"); a=("$@"); best=""; bq=999999999999; first=""
[ "${a[0]}" = inner ] || exec "$d/hgpN3" "$@"
run() { local p q; p=$(timeout $((SECONDS < 295 ? 300 - SECONDS : 1)) "$d/hgpN3" "${a[@]:0:20}" $1 $4 "${a[22]}" $2 $3 2>/dev/null)
  q=$(printf '%s\n' "$p" | awk '/^# INNER/ {for (i = 1; i <= NF; i++) {if ($i == "closed") c = $(i+1); if ($i == "quiet_ms") q = $(i+1)}} END {if (c == "true") print q}')
  [ -z "$first" ] && first=$p
  if [ -n "$q" ] && [ "$q" -lt "$bq" ]; then best=$p; bq=$q; fi; }
run 300 "6 600 0 0 2" "1 4" 20
if [ "$bq" -gt 60000 ]; then run 300 "6 800 1 0 2" "1 4" 20; fi
if [ -z "$best" ]; then run 300 "8 600 0 0 2" "1 4" 20; fi
if [ -z "$best" ]; then run 600 "7 1500 1 7 2" "1 4" 20; fi
printf '%s\n' "${best:-$first}"
