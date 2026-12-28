#!/bin/bash
# make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean
# make.sh all OUT [LANES] [BEGIN]      writes all texts, or those whose module name begins with BEGIN; OUT = - writes nothing and only compares every text with data/SUMS.tsv.zst
# Needs bash, python3 (3.8 or later), zstd, tar and a C++ compiler; reads only this folder. The compiled program is kept in build/ (or in $CELLS_BUILD).
set -eu
H=$(cd "$(dirname "$0")" && pwd)
B=${CELLS_BUILD:-$H/build}
if [ ! -x "$B/cells" ] || [ "$H/program/cells.cpp" -nt "$B/cells" ]; then
  mkdir -p "$B"
  "${CXX:-g++}" -O3 -march=native -ffp-contract=off -std=c++17 -o "$B/cells.$$" "$H/program/cells.cpp"
  mv "$B/cells.$$" "$B/cells"
fi
exec python3 -B "$H/program/texts.py" "$B/cells" "$@"
