#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of one module MF2M.<package>.K<n> or MF2M.<package>.L<n> to OUT/<its path>.lean
# needs python3 and zstd, for the K files also g++ (C++17, x86-64, with libquadmath).  The tube program is compiled once, into build/ here, or into OUT/.build when this folder cannot be written.
set -eu; H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd)
case $1 in *.K*)
  B=$H/build; { mkdir -p "$B" && [ -w "$B" ]; } 2> /dev/null || B=$O/.build; mkdir -p "$B"
  [ -x "$B/tubes" ] || { g++ -std=c++17 -O2 -ffp-contract=off -o "$B/tubes.$$" "$H/program/tubes/tubes.cpp" -lquadmath; mv "$B/tubes.$$" "$B/tubes"; }
  [ -s "$B/directions.tsv" ] || { zstd -dcq "$H/data/tubes/directions.tsv.zst" > "$B/directions.$$"; mv "$B/directions.$$" "$B/directions.tsv"; }
  export TUBES="$B/tubes" DIRECTIONS="$B/directions.tsv";; esac
python3 -B "$H/program/write_kill.py" "$1" "$O"
