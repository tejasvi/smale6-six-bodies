#!/bin/bash
# HGMP40/chartc.bin: the planner = program hgp22 beside this file; kits h (letters of larger boxes) and z; first line "#KIT .", then the cheapest finished plan (the kernel checks whatever plan comes). One limit of 240 s for the whole box
d=$(dirname "$(readlink -f "$0")"); a=("$@"); best=""; bq=999999999999; bk=z; first=""
[ "${a[0]}" = inner ] || exec "$d/hgp22" "$@"
run() { local p q; p=$(timeout $((SECONDS < 235 ? 240 - SECONDS : 1)) "$d/hgp22" "${a[@]:0:20}" $1 $4 "${a[22]}" $2 $3 2>/dev/null)
  q=$(printf '%s\n' "$p" | awk '/^# INNER/ {for (i = 1; i <= NF; i++) {if ($i == "closed") c = $(i+1); if ($i == "quiet_ms") q = $(i+1)}} END {if (c == "true") print q}')
  [ -z "$first" ] && first=$p
  if [ -n "$q" ] && [ "$q" -lt "$bq" ]; then best=$p; bq=$q; [ "$3" = "1 4" ] && bk=h || bk=z; fi; }
run 300 "6 600 0 0 1" "1 4" 20
if [ "$bq" -gt 15000 ]; then run 300 "6 600 0 0 1" "0 0" 20; fi
if [ -n "$best" ] && [ "$bq" -gt 60000 ]; then run 300 "6 800 1 0 1" "1 4" 20; run 300 "6 600 1 7 1" "1 4" 20; fi
if [ -z "$best" ]; then run 300 "8 600 0 0 1" "1 4" 20; fi
if [ -z "$best" ]; then run 300 "7 1500 1 7 2" "1 4" 20; fi
echo "#KIT $bk"; printf '%s\n' "${best:-$first}"
