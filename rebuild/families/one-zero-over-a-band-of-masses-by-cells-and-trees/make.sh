#!/bin/bash
# bash make.sh MODULE OUT        writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh @LIST OUT [LANES] every module of the file LIST (one name a line);   bash make.sh all OUT [LANES]   all of them
# needs python3 (3.8 or newer, nothing beside its own library), zstd and a C++ compiler (g++ or clang++, C++17); the program is compiled once into OUT/.program
set -eu
case "$1" in @*) list=@$(readlink -f "${1#@}") ;; *) list=$1 ;; esac
mkdir -p "$2/.program"
out=$(readlink -f "$2")
cd "$(dirname "$(readlink -f "$0")")"
if [ ! -x "$out/.program/cells" ]; then
  "${CXX:-g++}" -O3 -march=native -ffp-contract=off -std=c++17 -w -o "$out/.program/cells.$$" program/cells.cpp
  mv -f "$out/.program/cells.$$" "$out/.program/cells"
fi
exec python3 -I -B program/print_texts.py data "$out/.program/cells" "$out" "$list" ${3:-}
