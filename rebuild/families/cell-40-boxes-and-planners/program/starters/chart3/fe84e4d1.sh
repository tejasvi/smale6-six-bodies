#!/bin/bash
# HGM40/chart3.bin: the planner of HGM40.CmdW3 = program hgm6f beside this file, run with two settings; the cheaper finished plan is printed (the kernel checks whatever plan comes, so nothing here is trusted)
d=$(dirname "$(readlink -f "$0")"); a=("$@"); best=""; bq=999999999999; first=""
[ "${a[0]}" = inner ] || exec "$d/hgm6f" "$@"
for s in "6 600 0 0 1" "6 800 1 0 1"; do
  p=$(timeout 1800 "$d/hgm6f" "${a[@]:0:23}" $s 2>/dev/null)
  q=$(printf '%s\n' "$p" | awk '/^# INNER/ {for (i = 1; i <= NF; i++) {if ($i == "closed") c = $(i+1); if ($i == "quiet_ms") q = $(i+1)}} END {if (c == "true") print q}')
  [ -z "$first" ] && first=$p
  if [ -n "$q" ] && [ "$q" -lt "$bq" ]; then best=$p; bq=$q; fi
done
printf '%s\n' "${best:-$first}"
