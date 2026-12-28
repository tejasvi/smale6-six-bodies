#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean
# Needed: g++ with libquadmath, xz. The program is compiled once, into OUT/.phase (or $PHASE_BIN).
set -eu -o pipefail
m=$1; mkdir -p "$2"; out=$(cd "$2" && pwd); cd "$(dirname "$0")"; bin=${PHASE_BIN:-$out/.phase}
t=data/$(sed 's/[0-9]*$//' <<< "$m").xz; [ -s "$t" ] || { echo "this program writes no file $m" >&2; exit 2; }
[ -x "$bin" ] || { g++ -O3 -march=native -ffp-contract=off -std=c++17 -o "$bin.$$" program/phase.cpp -lquadmath; mv "$bin.$$" "$bin"; }
f=$out/$(tr . / <<< "$m").lean; mkdir -p "$(dirname "$f")"; "$bin" program/forms.txt <(xz -dc "$t") "$m" > "$f.$$" || { c=$?; : > "$f.$$"; unlink "$f.$$"; exit $c; }; mv "$f.$$" "$f"
