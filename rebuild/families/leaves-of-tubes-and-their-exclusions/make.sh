#!/bin/bash
# bash make.sh MODULE OUT      writes OUT/<path of MODULE>.lean. Needs python3 (3.9 or later) and a C++ compiler; the small program ptm_numbers is compiled once into OUT/.build.
# PTM_NUMBERS=/path/of/ptm_numbers: takes that one and compiles nothing.
set -eu; H=$(dirname "$(readlink -f "$0")"); M=$1 O=$2; mkdir -p "$O"
if [ -z "${PTM_NUMBERS:-}" ]; then
  PTM_NUMBERS=$(readlink -f "$O")/.build/ptm_numbers
  [ -x "$PTM_NUMBERS" ] || { mkdir -p "$O/.build"; ${CXX:-c++} -O3 -std=c++17 -ffp-contract=off -o "$PTM_NUMBERS.$$" "$H/program/ptm_numbers.cpp"; mv "$PTM_NUMBERS.$$" "$PTM_NUMBERS"; }
fi
export PTM_NUMBERS PYTHONDONTWRITEBYTECODE=1; exec python3 -I -B "$H/program/write.py" "$M" "$O"
