#!/bin/bash
# bash make.sh MODULE OUT [LANES]     writes the Lean text of MODULE to OUT/<its path>.lean
#   MODULE = all     every text of this folder, with LANES processes
#   MODULE = sums    no texts, only OUT/sums.tsv: module TAB SHA-256 of its text, for all of them
# Every text is compared with its published SHA-256 (data/sums.tsv.xz); end code 3 = a text differs.
# Needs python3 (no further package) and a C++ compiler. The small C++ program is compiled once, into OUT/.build, and used again.
set -eu
here=$(cd "$(dirname "$0")" && pwd); module=$1; out=$2; lanes=${3:-1}
mkdir -p "$out/.build"; out=$(cd "$out" && pwd); exe=$out/.build/tile_numbers
if [ ! -x "$exe" ]; then
  command -v "${CXX:-g++}" > /dev/null || { echo "make.sh needs a C++ compiler: g++, or its name in CXX" >&2; exit 2; }
  "${CXX:-g++}" -O2 -std=c++17 -ffp-contract=off -o "$exe.$$" "$here/program/tile_numbers.cpp"; mv "$exe.$$" "$exe"
fi
exec python3 -I -B "$here/program/write_text.py" "$exe" "$module" "$out" "$lanes"
