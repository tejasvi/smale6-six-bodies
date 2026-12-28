#!/bin/bash
# make.sh MODULE OUT          writes the Lean text of MODULE to OUT/<its path>.lean
# make.sh all OUT [LANES]     writes all texts; OUT = - writes nothing and only compares every text with data/sums.tsv.xz
# Needs bash, python3 (3.8 or later) and a C++17 compiler; reads only this folder. The compiled program is kept in build/ (or in $PIECES_BUILD).
set -eu
H=$(cd "$(dirname "$0")" && pwd)
B=${PIECES_BUILD:-$H/build}
mkdir -p "$B"
if [ ! -x "$B/pieces" ] || [ -n "$(find "$H/program" -newer "$B/pieces" \( -name '*.cpp' -o -name '*.h' \))" ]; then
  FUSED=; if grep -q -w fma /proc/cpuinfo 2>/dev/null && grep -q -w avx2 /proc/cpuinfo; then FUSED=-march=x86-64-v3; fi      # without a fused step the C library's fma gives the same digits, slowly
  "${CXX:-g++}" -O3 $FUSED -std=c++17 -ffp-contract=off -o "$B/pieces.$$" "$H/program/pieces.cpp"
  mv "$B/pieces.$$" "$B/pieces"
fi
PIECES="$B/pieces" exec python3 -B "$H/program/write.py" "$@"
