#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean (all files of its box, if the box is large). Needs a C++ compiler (g++ or clang++), python3 (3.9 or later) and zstd.
set -eu; H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
C=${CXX:-$(command -v g++ || command -v clang++ || echo c++)}; [ -n "${LEAVES:-}" ] || { "$C" -O2 -std=c++17 -ffp-contract=off -o "$T/leaves" "$H/program/leaves.cpp"; export LEAVES="$T/leaves"; }
"${PYTHON:-python3}" -B "$H/program/write_files.py" "$O" "$1"
