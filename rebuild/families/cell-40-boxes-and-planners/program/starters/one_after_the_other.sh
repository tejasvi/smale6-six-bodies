#!/bin/bash
# one_after_the_other.sh : lies as PACKAGE/NAME.bin where the starter NAME has several forms. Calls the forms that lie beside it (NAME.forms: one file name a line, the form that was used for most files first) until one of them gives a plan without an open part. When none does, the plan of the first form comes out, as if that form lay here alone. The kernel checks whatever plan comes
s=$(readlink -f "$0"); d=$(dirname "$s"); b=$(basename "$s" .bin); first=""; n=0
while read -r f <&3; do n=$((n + 1)); p=$("$d/$f" "$@"); [ $n = 1 ] && first=$p
  [ "${1:-}" = inner ] || break
  if printf '%s\n' "$p" | awk '$0 == "OPEN" || $0 == "CUT" || $0 == "NOCASES" {bad = 1} /^# INNER/ {n++} END {exit !(n == 1 && !bad)}'; then printf '%s\n' "$p"; exit 0; fi
done 3< "$d/$b.forms"
printf '%s\n' "$first"
