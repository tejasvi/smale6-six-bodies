#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean
# Needed: g++ with libquadmath, xz. The program is compiled once, into OUT/.parts (or $PARTS_BIN).
set -eu -o pipefail
m=$1; mkdir -p "$2"; out=$(cd "$2" && pwd); cd "$(dirname "$0")"; bin=${PARTS_BIN:-$out/.parts}
t=data/${m%.*}.xz; [ -s "$t" ] || { echo "this program writes no file $m" >&2; exit 2; }
[ -x "$bin" ] || { g++ -O3 -march=native -ffp-contract=off -std=c++17 -o "$bin.$$" program/parts.cpp -lquadmath; mv "$bin.$$" "$bin"; }
f=$out/$(tr . / <<< "$m").lean; mkdir -p "$(dirname "$f")"; "$bin" program/kit.txt <(xz -dc "$t") "$m" > "$f.$$"; mv "$f.$$" "$f"
