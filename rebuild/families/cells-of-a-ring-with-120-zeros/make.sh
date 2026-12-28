#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE (a name P1L.ChildBL... or one of names/cells_with_records.list) to OUT/<its path>.lean.
# Needs a C++ compiler (g++ or clang++) and the command zstd, nothing else. CHILDREC=<compiled program> saves the compiling.
set -eu; H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
command -v zstd > /dev/null || { echo "the command zstd is missing" >&2; exit 2; }
C=${CXX:-$(command -v g++ || command -v clang++ || echo c++)}; [ -n "${CHILDREC:-}" ] || { "$C" -O2 -std=c++17 -ffp-contract=off -pthread -o "$T/childrec" "$H/program/childrec.cpp"; CHILDREC="$T/childrec"; }
"$CHILDREC" write "$H/data" "$O" "$1"
