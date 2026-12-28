#!/bin/bash
# table.sh FOLDER .. > table.tsv: one line for every compiled module below the folders: module name TAB path. A module Some.Thing lies at FOLDER/Some/Thing.olean. Ends with a fault when a folder cannot be read or a name comes twice
set -u -o pipefail; for d in "$@"; do [ -d "$d" ] && [ -r "$d" ] || { echo "not a folder that can be read: $d" >&2; exit 2; }; done
for d in "$@"; do d=$(cd "$d" && pwd) || exit 1; find "$d" -name "*.olean" ! -name "*.*.olean" -printf "%P\n" | awk -v d="$d" "{m=\$0; sub(/\.olean\$/, \"\", m); gsub(\"/\", \".\", m); print m \"\t\" d \"/\" \$0}" || exit 1; done | LC_ALL=C sort | awk -F"\t" "\$1==l {print \"twice: \" \$1 > \"/dev/stderr\"; b=1} {l=\$1; print} END {exit b}"
