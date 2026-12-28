#!/bin/bash
# bash make_all.sh OUT PROCESSES [LIST] : writes all texts of this folder (or those of LIST, one module a line), one form of the last digits after the other.  With - for OUT it writes nothing and prints module and SHA-256 of each
set -eu; H=$(cd "$(dirname "$0")" && pwd); if [ "$1" = - ]; then O=-; else mkdir -p "$1"; O=$(cd "$1" && pwd); fi; T=$(mktemp -d); trap 'find "$T" -delete' EXIT; . "$H/settings.sh"
if [ -n "${3:-}" ]; then sed 's/Facts$//' "$3" | sort -u > "$T/want"; else cut -f1 "$H/data/files.tsv" | sort -u > "$T/want"; fi
for f in amd512 intel512 avx2; do
  awk -F'\t' -v f="$f" 'NR == FNR {w[$1] = 1; next} $7 == f && $1 in w {print $1}' "$T/want" "$H/data/files.tsv" > "$T/list"; [ -s "$T/list" ] || continue
  form "$f"; echo "form $f: $(wc -l < "$T/list") pairs" >&2; LD_PRELOAD="$SAME" "${PYTHON:-python3}" "$H/program/write_tubes.py" "$O" "@$T/list" "$2"
done
