#!/bin/bash
# HGM40/chart3.bin, version 2: the planner of HGM40.CmdW3 = program hgm7f beside this file; a cheap plan is taken at once, else up to five settings are run and the cheapest finished plan is printed (the kernel checks whatever plan comes, so nothing here is trusted)
d=$(dirname "$(readlink -f "$0")"); a=("$@"); best=""; bq=999999999999; first=""
[ "${a[0]}" = inner ] || exec "$d/hgm7f" "$@"
run() { local p q; p=$(timeout 2400 "$d/hgm7f" "${a[@]:0:23}" $1 2>/dev/null)
  q=$(printf '%s\n' "$p" | awk '/^# INNER/ {for (i = 1; i <= NF; i++) {if ($i == "closed") c = $(i+1); if ($i == "quiet_ms") q = $(i+1)}} END {if (c == "true") print q}')
  [ -z "$first" ] && first=$p
  if [ -n "$q" ] && [ "$q" -lt "$bq" ]; then best=$p; bq=$q; fi; }
run "6 600 0 0 1"
if [ "$bq" -gt 60000 ]; then run "6 800 1 0 1"; run "6 600 1 7 1"; fi
if [ -z "$best" ]; then run "7 1500 1 7 2"; fi
if [ -z "$best" ]; then run "8 1500 1 0 2"; fi
printf '%s\n' "${best:-$first}"
