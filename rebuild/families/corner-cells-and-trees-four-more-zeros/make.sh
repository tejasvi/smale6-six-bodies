#!/bin/bash
# bash make.sh MODULE OUT        writes the Lean text of MODULE into the folder OUT, under its module path
# bash make.sh all OUT [LANES]   writes all files
# CELL_NUMBERS=/path/to/program  a compiled cell_numbers to be used; else program/cell_numbers.cpp is compiled once into build/
set -eu
H=$(cd "$(dirname "$0")" && pwd)
if [ -z "${CELL_NUMBERS:-}" ]; then
  export CELL_NUMBERS="$H/build/cell_numbers"
  if [ ! -x "$CELL_NUMBERS" ]; then mkdir -p "$H/build"; "${CXX:-c++}" -O3 -std=c++17 -ffp-contract=off -o "$CELL_NUMBERS.tmp$$" "$H/program/cell_numbers.cpp"; mv "$CELL_NUMBERS.tmp$$" "$CELL_NUMBERS"; fi
fi
python3 -I -B "$H/program/write_texts.py" "$H/data" "$1" "$2" "${3:-1}"
