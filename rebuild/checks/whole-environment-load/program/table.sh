#!/bin/bash
# table.sh FOLDER .. > table.tsv: one line for every compiled module below the folders: module name TAB path. A module Some.Thing lies at FOLDER/Some/Thing.olean. Ends with a fault when a name comes twice
set -u; for d in "$@"; do d=$(cd "$d" && pwd) || exit 1; find "$d" -name '*.olean' ! -name '*.*.olean' -printf '%P\n' | awk -v d="$d" '{m=$0; sub(/\.olean$/, "", m); gsub("/", ".", m); print m "\t" d "/" $0}'; done | LC_ALL=C sort | awk -F'\t' '$1==l {print "twice: " $1 > "/dev/stderr"; b=1} {l=$1; print} END {exit b}'
