#!/bin/bash
# HGMS40/chartS2.bin: pair planner of the SECOND chart for the command xchart_box: program hgpS6 beside this file (leaf of the sum over the three edges, halves by the movement of the letters = thousands digit of the last setting), then another part program ../SCLU/hgpU2b (zone leaf, combined test); the cheapest finished plan comes out, 2,700 s by the clock in all (the kernel checks whatever plan comes)
d=$(dirname "$(readlink -f "$0")"); a=("$@"); best=""; bq=999999999; first=""; U="$d/../SCLU/hgpU2b"
[ "${a[0]}" = inner ] || exec "$d/hgpS6" "$@"
# run PROGRAM BUDGET(quiet s) SETTINGS DEPTH
run() { local p q b=$2; [ -x "$1" ] || return; [ -n "$best" ] && [ $((bq / 1000 + 1)) -lt "$b" ] && b=$((bq / 1000 + 1)); p=$(timeout $((SECONDS < 2695 ? 2700 - SECONDS : 1)) "$1" "${a[@]:0:20}" $b $4 "${a[22]}" $3 1 4 2>/dev/null)
  q=$(printf '%s\n' "$p" | awk '/^# INNER/ {for (i = 1; i <= NF; i++) {if ($i == "closed") c = $(i+1); if ($i == "quiet_ms") q = $(i+1)}} END {if (c == "true") print q}')
  [ -z "$first" ] && first=$p
  if [ -n "$q" ] && [ "$q" -lt "$bq" ]; then best=$p; bq=$q; fi; }
run "$d/hgpS6" 400 "6 600 0 0 1002" 22
if [ "$bq" -gt 150000 ]; then run "$d/hgpS6" 300 "6 600 0 0 2" 20; fi
if [ -z "$best" ]; then run "$U" 300 "6 600 0 0 2" 20; fi
if [ -z "$best" ]; then run "$d/hgpS6" 1500 "6 1500 0 0 1002" 28; fi
if [ -z "$best" ]; then run "$U" 1200 "6 1500 0 0 2" 26; fi
if [ -z "$best" ]; then run "$d/hgpS6" 3000 "8 1500 0 0 1002" 30; fi
printf '%s\n' "${best:-$first}"
