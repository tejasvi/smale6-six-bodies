#!/bin/bash
# bash make.sh MODULE OUT      the Lean text of MODULE, written to OUT/<its path>.lean
# Needs a C++ compiler (g++, or CXX=..) with the library GMP, zstd and python3 (or PYTHON=..), no other package. The same bytes on every processor.
set -eu; H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
"${CXX:-g++}" -O2 -o "$T/numbers" "$H/program/numbers.cpp" -lgmp
"${PYTHON:-python3}" -B "$H/program/write_texts.py" "$T/numbers" "$T" "$O" "$1"
