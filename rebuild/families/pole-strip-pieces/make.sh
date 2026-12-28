#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean; with a leaf its tube comes too. Reads only this folder. Needs python3 with numpy, and a C compiler.
# Code 0: every text written has the published sum. Code 3: written, but not the published text (a sentence says so).
set -eu; M=$1; mkdir -p "$2"; OUT=$(cd "$2" && pwd); HERE=$(cd "$(dirname "$0")" && pwd); CC=${CC:-cc}; P=$HERE/program
if [ -z "${NUMBERS_LIB:-}" ] || [ -z "${ROW_TEST_LIB:-}" ]; then      # the two C files are compiled once for each user, under a name of their own, and renamed when they are whole
  command -v "$CC" > /dev/null || { echo "a C compiler is needed (cc, or CC=...)"; exit 2; }
  whole() { [ -O "$1" ] && [ -s "$1/numbers.so" ] && [ -s "$1/row_test.so" ]; }
  L=${TMPDIR:-/tmp}/pole-strip-pieces-$(id -u)-$(cat "$P/numbers.c" "$P/row_test.c" | cksum | cut -d' ' -f1)
  if ! whole "$L"; then
    B=$(mktemp -d "$L.XXXXXX"); "$CC" -O2 -shared -fPIC -o "$B/row_test.so" "$P/row_test.c"
    "$CC" -O3 -ffp-contract=off -march=native -shared -fPIC -o "$B/numbers.so" "$P/numbers.c" -lm 2> /dev/null || "$CC" -O3 -ffp-contract=off -shared -fPIC -o "$B/numbers.so" "$P/numbers.c" -lm
    mv -T "$B" "$L" 2> /dev/null || { whole "$L" && rm -r -- "$B"; } || L=$B
  fi
  export NUMBERS_LIB=$L/numbers.so ROW_TEST_LIB=$L/row_test.so
fi
exec "${PYTHON:-python3}" -I -B "$P/piece.py" "$M" "$OUT"
