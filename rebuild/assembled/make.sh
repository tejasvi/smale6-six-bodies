#!/bin/bash
# make.sh MODULE OUT LIB [check] : assembles MODULE out of its compiled parts.
#   LIB   a folder with the compiled parts, each at the path of its module name (A.B.c at A/B/c.olean); several folders: separated by ':'
#   OUT   the assembled file is written to OUT/<path of MODULE>.olean, as Lean writes a file. Its published sum is that of the form in which the files are kept (folder stored-form).
#   check with this word the result is also compared with its parts, declaration by declaration (program/check.lean)
# Needs Lean 4.35.0 ("lean" in the PATH, or its path in the variable LEAN) and zstd. No network, nothing else is read.
set -euo pipefail; export LC_ALL=C; H=$(cd "$(dirname "$0")" && pwd); m=${1:?MODULE}; o=${2:?OUT}; l=${3:?LIB}; L=${LEAN:-lean}
mkdir -p "$o"; o=$(cd "$o" && pwd); w="$o/.assembled"; mkdir -p "$w"
for t in files parts; do [ -s "$w/$t.tsv" ] || { zstd -q -dc "$H/data/$t.tsv.zst" > "$w/$t.$$" && mv "$w/$t.$$" "$w/$t.tsv"; }; done   # unpacked once
line() { awk -F '\t' -v m="$m" '($1 "") == (m "") { print; f = 1; exit } END { exit !f }' "$1" || { echo "make.sh: $m is no assembled file" >&2; exit 1; }; }      # the line whose FIRST field is the name; a name can also stand at the end of the imports of another line
t="$w/$m.$$"; line "$w/files.tsv" > "$t.f"; line "$w/parts.tsv" | cut -f 2 | tr ',' '\n' > "$t.parts"; name=$(cut -f 2 "$t.f"); cut -f 3 "$t.f" | tr ',' '\n' > "$t.imports"
f="$o/$(tr '.' '/' <<< "$m").olean"
"$L" --run "$H/program/assemble.lean" "$l" "$t.parts" "$t.imports" "$name" "$f" "$t.log"
if [ "${4:-}" = check ]; then cut -f 4 "$t.f" | tr ',' '\n' | sed '/^$/d; s/=/\t/' > "$t.held"; "$L" --run "$H/program/check.lean" "$f" "$l" "$t.parts" "$t.held"; fi
