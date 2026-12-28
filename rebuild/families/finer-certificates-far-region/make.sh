#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean and holds it against its SHA-256 in data/index.tsv.xz
# Needed: a C++17 compiler with 128-bit integers (g++, or another one in $CXX), xz. The program is compiled once, into OUT/.expand (or $EXPAND_BIN).
set -eu -o pipefail
m=$1; mkdir -p "$2"; out=$(cd "$2" && pwd); cd "$(dirname "$0")"; bin=${EXPAND_BIN:-$out/.expand}
b=$(xz -dc data/index.tsv.xz | awk -F'\t' -v m="$m" '$1 == m {print $2, $3}'); [ -n "$b" ] || { echo "this program writes no file $m" >&2; exit 2; }
s=${b#* }; b=${b% *}; [ -s "data/$b.xz" ] || { echo "the block $b is missing" >&2; exit 3; }
[ -x "$bin" ] || { ${CXX:-g++} -O3 -march=native -ffp-contract=off -std=c++17 -o "$bin.$$" program/expand.cpp; mv "$bin.$$" "$bin"; }
f=$out/$(tr . / <<< "$m").lean; mkdir -p "$(dirname "$f")"; "$bin" program/equations.txt <(xz -dc "data/$b.xz") "$m" > "$f.$$"
[ "$(sha256sum < "$f.$$" | cut -c1-64)" = "$s" ] || { echo "$m: the text has another SHA-256 than the one in data/index.tsv.xz" >&2; exit 4; }
mv "$f.$$" "$f"
