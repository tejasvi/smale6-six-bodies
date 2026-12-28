#!/bin/bash
# bash make_many.sh NAMES OUT    NAMES: a file with one module a line; LANES=<n> processes side by side (else one a processor)
# PYTHON=<program>           a Python with numpy 2.5 (else python3); CC=<compiler>; CELL_LIB=<folder> holds the two compiled C programs already
set -eu
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
if [ -z "${CELL_LIB:-}" ]; then
  CELL_LIB=$(mktemp -d); trap 'rm -rf "$CELL_LIB"' EXIT
  ${CC:-cc} -O3 -march=x86-64-v3 -shared -fPIC -o "$CELL_LIB/row_test.so" "$HERE/program/row_test.c"
  ${CC:-cc} -O3 -mfma -ffp-contract=off -shared -fPIC -o "$CELL_LIB/product.so" "$HERE/program/product.c" -lm
fi
export CELL_LIB
"${PYTHON:-python3}" -B "$HERE/program/write_texts.py" --many "$1" "$2"
