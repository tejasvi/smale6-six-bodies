#!/bin/bash
# make.sh MODULE OUT: lays the text of MODULE into OUT, and the slab of numbers that Lean reads while it compiles this text. Needs awk, tar, zstd and perl.
# Start Lean inside OUT: the texts name their slab by a path from there.
set -eu -o pipefail
H=$(cd "$(dirname "$0")" && pwd); M=$1; mkdir -p "$2"; O=$(cd "$2" && pwd)
s=$(awk -F'\t' -v m="$M" '($1"")==(m""){print $2; exit}' "$H/data/tables_of_each_file.tsv"); [ -n "$s" ] || { echo "no file $M"; exit 1; }
put() { mkdir -p "$(dirname "$O/$1")"; cat > "$O/$1.part$$" && mv "$O/$1.part$$" "$O/$1"; }     # written under another name, then renamed
zstd -dcq --long=27 "$H/data/slabs.tar.zst" | tar -x -O -f - "$s.hex" | perl -ne 's/\s//g; print pack("H*", $_)' | put "$s"
zstd -dcq --long=27 "$H/data/texts.tar.zst" | tar -x -O -f - "$M.lean" | put "$M.lean"
