#!/bin/bash
# bash make.sh MODULE OUT      writes OUT/<path of MODULE>.lean. Needs python3 (3.9 or later) and a C++ compiler; the small program chart_numbers is compiled once into OUT/.build.
# CHART_NUMBERS=/path/of/chart_numbers: takes that one and compiles nothing.
set -eu; H=$(dirname "$(readlink -f "$0")"); M=$1 O=$2; mkdir -p "$O"
if [ -z "${CHART_NUMBERS:-}" ]; then
  CHART_NUMBERS=$(readlink -f "$O")/.build/chart_numbers
  [ -x "$CHART_NUMBERS" ] || { mkdir -p "$O/.build"; ${CXX:-c++} -O3 -std=c++17 -ffp-contract=off -o "$CHART_NUMBERS.$$" "$H/program/chart_numbers.cpp"; mv "$CHART_NUMBERS.$$" "$CHART_NUMBERS"; }
fi
export CHART_NUMBERS PYTHONDONTWRITEBYTECODE=1; exec python3 -I -B "$H/program/write.py" "$M" "$O"
