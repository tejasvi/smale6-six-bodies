#!/bin/bash
# make_many.sh NAMES OUT [LANES]      writes the Lean texts of all modules that stand in the file NAMES (one name a line) to OUT/<path>.lean, with LANES processes (default: one for each processor)
# Every pack of texts and every piece of cells that is needed is opened once for all names. End code 1 when a name is not in this folder; the others are written.
# Needs the same as make.sh; the compiled program is the same one and is kept in the same place.
set -eu
H=$(cd "$(dirname "$0")" && pwd)
B=${CELLS_BUILD:-$H/build}
if [ ! -x "$B/cells" ] || [ "$H/program/cells.cpp" -nt "$B/cells" ]; then
  mkdir -p "$B"
  "${CXX:-g++}" -O3 -march=native -ffp-contract=off -std=c++17 -o "$B/cells.$$" "$H/program/cells.cpp"
  mv "$B/cells.$$" "$B/cells"
fi
exec python3 -B "$H/program/make_many.py" "$B/cells" "$@"
