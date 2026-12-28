#!/bin/bash
# HGMS40/chartS8.bin: pair planner of the SECOND chart for the command nchart_box; program hgpT15 beside this file (with the regular fold test; numbers of the Hoelder test refined on every box; as the program before, and the light mass from the sum over the edges with the energy from the row of the second or third body), then another part program ../SCLU/hgpU2b only when the first one did not end by its budget; the cheapest finished plan comes out, 900 s by the clock in all (the kernel checks whatever plan comes)
# a box that needs more than about 300 quiet s ends OPEN soon and is cut into 16 pieces: that is quicker than one core that checks it for half an hour
d=$(dirname "$(readlink -f "$0")"); a=("$@"); best=""; bq=999999999; first=""; U="$d/../SCLU/hgpU2b"; cut=""
[ "${a[0]}" = inner ] || exec "$d/hgpT15" "$@"
# run PROGRAM BUDGET(quiet s) SETTINGS DEPTH
run() { local p q b=$2; [ -x "$1" ] || return; [ -n "$best" ] && [ $((bq / 1000 + 1)) -lt "$b" ] && b=$((bq / 1000 + 1)); p=$(timeout $((SECONDS < 895 ? 900 - SECONDS : 1)) "$1" "${a[@]:0:20}" $b $4 "${a[22]}" $3 1 4 2>/dev/null)
  q=$(printf '%s\n' "$p" | awk '/^# INNER/ {for (i = 1; i <= NF; i++) {if ($i == "closed") c = $(i+1); if ($i == "quiet_ms") q = $(i+1)}} END {if (c == "true") print q}')
  cut=$(printf '%s\n' "$p" | awk '/^# INNER/ {for (i = 1; i <= NF; i++) if ($i == "cut") c = $(i+1)} END {print (c == "" ? "true" : c)}')
  nor=$(printf '%s\n' "$p" | awk '/^# INNER/ {for (i = 1; i <= NF; i++) if ($i == "noreg") c = $(i+1)} END {print c + 0}')
  [ -z "$first" ] && first=$p
  if [ -n "$q" ] && [ "$q" -lt "$bq" ]; then best=$p; bq=$q; fi; }
run "$d/hgpT15" 320 "6 600 0 0 1002" 26
# many boxes left out for the size of their list of living squares (first number of the setting): once more with a higher limit
if [ -z "$best" ] && [ "${nor:-0}" -gt 9 ]; then run "$d/hgpT15" 320 "6 3000 0 0 1002" 26; fi
if [ -z "$best" ] && [ "$cut" = false ]; then run "$U" 300 "6 600 0 0 2" 20; fi
printf '%s\n' "${best:-$first}"
