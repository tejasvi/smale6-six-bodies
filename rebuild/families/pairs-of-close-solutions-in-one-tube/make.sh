#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean, together with the other texts of its block (at most 300 texts, 10 to 35 seconds)
# make.sh b017 OUT: writes the texts of block 17; make.sh all OUT: writes all texts. For a list of names: make_many.sh
# Calls may run side by side, also into the same OUT: each works in a folder OUT/.texts.* of its own, and a finished text comes into its place by one rename (a call that was stopped leaves its folder behind).
# Needs bash, awk, tar, zstd and a C++17 compiler (CXX, default g++) for x86-64. Reads only this folder; the compiled program is kept in program/.
set -eu -o pipefail
m=$1; mkdir -p "$2"; out=$(readlink -f "$2"); cd "$(dirname "$(readlink -f "$0")")"
case $m in
  all) B=$(cd data && echo b*.zst);;
  b[0-9][0-9][0-9]) B=$m.zst;;
  *) B=$(zstd -dcq data/index.tsv.zst | awk -F'\t' -v m="$m" '$1 == m {b = $2 ".zst"} END {print b}'); [ -n "$B" ] || { echo "$m does not stand in data/index.tsv.zst" >&2; exit 1; };;
esac
x=program/pair_texts; [ -w program ] || x=$out/.pair_texts
[ -x "$x" ] || { "${CXX:-g++}" -O2 -std=c++17 -ffp-contract=off -w -o "$x.$$" program/pair_texts.cpp; mv -f "$x.$$" "$x"; }
for b in $B; do
  [ -s "data/$b" ] || { echo "data/$b is missing: it is a large file of this folder, see DATA.tsv" >&2; exit 1; }
  t=$(mktemp -d "$out/.texts.XXXXXX"); zstd -dcq --long=27 "data/$b" | "$x" unpack program/systems.txt | tar -C "$t" -xf -
  find "$t" -name '*.lean' -printf '%P\n' | while IFS= read -r p; do mkdir -p "$out/$(dirname "$p")"; mv -f "$t/$p" "$out/$p"; done
  find "$t" -depth -type d -exec rmdir {} +
done
