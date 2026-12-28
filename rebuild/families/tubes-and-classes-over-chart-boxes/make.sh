#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh --all OUT [LANES]   writes all texts of this folder
# The number program is compiled once into OUT/.program (GCC or Clang on a 64-bit machine), or taken from the variable TUBE_NUMBERS.
set -eu
[ $# -ge 2 ] || { echo "usage: bash make.sh MODULE OUT | bash make.sh --all OUT [LANES]"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
if [ -z "${TUBE_NUMBERS:-}" ]; then
  TUBE_NUMBERS=$out/.program/tube_numbers
  if [ ! -x "$TUBE_NUMBERS" ]; then
    mkdir -p "$out/.program"
    new=$TUBE_NUMBERS.$$   # a name of its own for each call, so that calls side by side do not disturb each other
    ${CXX:-c++} -O3 -std=c++17 -ffp-contract=off -o "$new" "$here/program/tube_numbers.cpp"
    mv "$new" "$TUBE_NUMBERS"
  fi
fi
export TUBE_NUMBERS
if [ "$1" = --all ]; then shift 2; exec python3 -I -B "$here/program/make_text.py" --all "$out" "$@"; fi
exec python3 -I -B "$here/program/make_text.py" "$1" "$out"
