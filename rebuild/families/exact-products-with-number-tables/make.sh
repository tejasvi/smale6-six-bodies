#!/bin/bash
# make.sh MODULE OUT: lays the text of MODULE into OUT, and the number tables that Lean reads while it compiles this text. Needs awk, tar, zstd and perl.
# Start Lean inside OUT: the texts name their tables by a path from there.
set -eu -o pipefail
H=$(cd "$(dirname "$0")" && pwd); M=$1; mkdir -p "$2"; O=$(cd "$2" && pwd); f=$(tr . / <<< "$M").lean; X=$H/data/kept_as_hexadecimal_text.txt
awk -F'\t' -v m="$M" '($1"")==(m""){n=1} END{exit !n}' "$H/data/new_sums.tsv" || { echo "no file $M"; exit 1; }
zstd -dcq --long=27 "$H/data/texts.tar.zst" | tar -x -f - -C "$O" "./$f"
wanted() { awk -F'\t' -v m="$M" -v p="$1" '($1"")==(m"") && index($2,p)==1{x=$2; sub(/^data\//,"",x); print x}' "$H/data/tables_of_each_file.tsv"; }
take() {     # PACK, first part of the tables' names, folder in OUT
  local w; w=$(wanted "$2"); [ -n "$w" ] || return 0; mkdir -p "$O/$3"
  zstd -dcq --long=27 "$H/data/$1.tar.zst" | tar -x -f - -C "$O/$3" -T <(grep -v -x -F -f "$X" <<< "$w" || true)
  while read -r x; do mkdir -p "$O/$3/$(dirname "$x")"; zstd -dcq --long=27 "$H/data/$1.tar.zst" | tar -x -O -f - "$x.hex" | perl -ne 's/\s//g; print pack("H*", $_)' > "$O/$3/$x"; done < <(grep -x -F -f "$X" <<< "$w" || true); }
take C116gX data/C116gX/ data; take SmP1 data/SmP1/ data; take S1Col S1Col/ .
