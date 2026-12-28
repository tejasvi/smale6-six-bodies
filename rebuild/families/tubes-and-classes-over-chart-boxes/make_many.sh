#!/bin/bash
# bash make_many.sh NAMES OUT [LANES]   writes the Lean texts of all modules in the file NAMES (one name a line) to OUT/<its path>.lean, LANES processes at a time
# The number program is compiled once, as in make.sh; the tables are read once. End code 1 = a name is not here; all others are written.
set -eu
[ $# -ge 2 ] || { echo "usage: bash make_many.sh NAMES OUT [LANES]"; exit 2; }
[ -r "$1" ] || { echo "no such file: $1" >&2; exit 1; }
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
exec python3 -I -B "$here/program/make_names.py" "$1" "$out" "${3:-1}"
