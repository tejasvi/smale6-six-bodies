#!/bin/bash
# make.sh MODULE OUT          writes the Lean text of MODULE (<library>.<zero>.A<number>) to OUT/<its path>.lean
# make.sh all OUT [LANES]     writes all texts; OUT = - writes nothing and only compares every text with data/sums.tsv.xz
# Needs bash, python3 (3.8 or later) and a C++17 compiler; reads only this folder. The compiled program is kept in build/ (or in $NUMBERS_BUILD).
set -eu
H=$(cd "$(dirname "$0")" && pwd)
B=${NUMBERS_BUILD:-$H/build}
mkdir -p "$B"
if [ ! -x "$B/chart_numbers" ] || [ "$H/program/chart_numbers.cpp" -nt "$B/chart_numbers" ]; then
  "${CXX:-g++}" -O3 -march=native -ffp-contract=off -std=c++17 -o "$B/chart_numbers.$$" "$H/program/chart_numbers.cpp"
  mv "$B/chart_numbers.$$" "$B/chart_numbers"
fi
CHART_NUMBERS="$B/chart_numbers" exec python3 -B "$H/program/leaves.py" "$@"
