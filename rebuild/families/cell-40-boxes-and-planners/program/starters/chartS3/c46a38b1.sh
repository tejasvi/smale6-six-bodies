#!/bin/bash
# HGMS40/chartS3.bin: pair planner of the SECOND chart for the command ychart_box: program hgpS7 beside this file (leaf of the sum over the three edges, halves by the movement of the letters = thousands digit of the last setting), then another part program ../SCLU/hgpU2b (zone leaf, combined test); the cheapest finished plan comes out, 2,700 s by the clock in all (the kernel checks whatever plan comes)
d=$(dirname "$(readlink -f "$0")"); a=("$@"); best=""; bq=999999999; first=""; U="$d/../SCLU/hgpU2b"
[ "${a[0]}" = inner ] || exec "$d/hgpS7" "$@"
# run PROGRAM BUDGET(quiet s) SETTINGS DEPTH
run() { local p q b=$2; [ -x "$1" ] || return; [ -n "$best" ] && [ $((bq / 1000 + 1)) -lt "$b" ] && b=$((bq / 1000 + 1)); p=$(timeout $((SECONDS < 2695 ? 2700 - SECONDS : 1)) "$1" "${a[@]:0:20}" $b $4 "${a[22]}" $3 1 4 2>/dev/null)
  q=$(printf '%s\n' "$p" | awk '/^# INNER/ {for (i = 1; i <= NF; i++) {if ($i == "closed") c = $(i+1); if ($i == "quiet_ms") q = $(i+1)}} END {if (c == "true") print q}')
  [ -z "$first" ] && first=$p
  if [ -n "$q" ] && [ "$q" -lt "$bq" ]; then best=$p; bq=$q; fi; }
# hundreds digit of the last setting: 3 = every living square is divided to level 8, 4 = to level 9 (before: to level 6, deeper only without growth); that closes the squares beside a near collision
run "$d/hgpS7" 300 "6 600 0 0 1002" 20
if [ "$bq" -gt 200000 ]; then run "$d/hgpS7" 700 "6 3000 0 0 1302" 24; fi
if [ -z "$best" ]; then run "$d/hgpS7" 4000 "6 3000 0 0 1302" 30; fi
if [ -z "$best" ]; then run "$d/hgpS7" 6000 "6 4000 0 0 1402" 30; fi
if [ -z "$best" ]; then run "$U" 600 "6 1500 0 0 2" 24; fi
printf '%s\n' "${best:-$first}"
