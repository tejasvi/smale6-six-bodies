#!/bin/bash
# HGMP40/chartb.bin: the planner with both kits = program hgp19 beside this file (last argument 1 = exact letters, 0 = without); first line "#KIT q" or "#KIT z", then the cheapest finished plan (the kernel checks whatever plan comes). One limit of 300 s for the whole box; a box without a plan after 14 halvings gets 20
d=$(dirname "$(readlink -f "$0")"); a=("$@"); best=""; bq=999999999999; bk=z; first=""
[ "${a[0]}" = inner ] || exec "$d/hgp19" "$@"
run() { local p q; p=$(timeout $((SECONDS < 295 ? 300 - SECONDS : 1)) "$d/hgp19" "${a[@]:0:20}" $1 $4 "${a[22]}" $2 $3 2>/dev/null)
  q=$(printf '%s\n' "$p" | awk '/^# INNER/ {for (i = 1; i <= NF; i++) {if ($i == "closed") c = $(i+1); if ($i == "quiet_ms") q = $(i+1)}} END {if (c == "true") print q}')
  [ -z "$first" ] && first=$p
  if [ -n "$q" ] && [ "$q" -lt "$bq" ]; then best=$p; bq=$q; [ "$3" = 1 ] && bk=q || bk=z; fi; }
run 300 "6 600 0 0 1" 1 14
if [ "$bq" -gt 15000 ]; then run 300 "6 600 0 0 1" 0 14; fi
if [ -n "$best" ] && [ "$bq" -gt 60000 ]; then run 300 "6 800 1 0 1" 1 14; run 300 "6 600 1 7 1" 1 14; fi
if [ -z "$best" ]; then run 300 "8 600 0 0 1" 1 20; fi
if [ -z "$best" ]; then run 300 "7 1500 1 7 2" 1 20; fi
if [ -z "$best" ]; then run 600 "6 600 0 0 1" 1 20; fi
echo "#KIT $bk"; printf '%s\n' "${best:-$first}"
