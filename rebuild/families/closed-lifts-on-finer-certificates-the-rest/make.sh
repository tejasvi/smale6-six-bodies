#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean and holds it against its SHA-256 in data/index.tsv.xz
# Needed: g++ with libquadmath, xz, tar. The program is compiled once, into OUT/.expand (or $EXPAND_BIN).
# The tar files of DATA.tsv belong into this folder; a call takes the one block that it needs out of them (into data/, or into OUT/.blocks where this folder cannot be written).
# For many modules it is faster to unpack them once, in this folder:   for f in blocks_*.tar; do tar -xf "$f"; done
set -eu -o pipefail
m=$1; mkdir -p "$2"; out=$(cd "$2" && pwd); cd "$(dirname "$0")"; bin=${EXPAND_BIN:-$out/.expand}
block() {     # prints the place of block $1; if it is not unpacked yet, this one member is taken out of its tar file
  local d t p; for d in data "$out/.blocks"; do [ -s "$d/$1.xz" ] && { echo "$d/$1.xz"; return 0; }; done
  d=data; [ -w data ] || { d=$out/.blocks; mkdir -p "$d"; }; p=$d/.$1.$BASHPID
  for t in blocks_*.tar; do tar -tf "$t" "data/$1.xz" > /dev/null 2>&1 || continue; tar -xOf "$t" "data/$1.xz" > "$p" && mv "$p" "$d/$1.xz" && { echo "$d/$1.xz"; return 0; }; done
  echo "the block $1 is not here: the tar files of DATA.tsv belong into this folder" >&2; return 1; }
b=$(xz -dc data/index.tsv.xz | awk -F'\t' -v m="$m" '$1 == m {print $2, $3}'); [ -n "$b" ] || { echo "this program writes no file $m" >&2; exit 2; }
s=${b#* }; b=$(block "${b% *}") || exit 3
[ -x "$bin" ] || { g++ -O3 -march=native -ffp-contract=off -std=c++17 -o "$bin.$$" program/expand.cpp -lquadmath; mv "$bin.$$" "$bin"; }
f=$out/$(tr . / <<< "$m").lean; mkdir -p "$(dirname "$f")"; "$bin" program/equations.txt <(xz -dc "$b") "$m" > "$f.$$"
[ "$(sha256sum < "$f.$$" | cut -c1-64)" = "$s" ] || { echo "$m: the text has another SHA-256 than the one in data/index.tsv.xz" >&2; exit 4; }
mv "$f.$$" "$f"
