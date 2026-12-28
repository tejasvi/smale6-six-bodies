#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean; the text of the tubes that it reads has to stand below OUT (see README.md)
# needs python3 with numpy and a C compiler; PK2K=<compiled library> saves the compiling when many files are written
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
if [ -z "${PK2K:-}" ]; then
  t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
  "${CC:-cc}" -O2 -ffp-contract=off -shared -fPIC -o "$t/pk2k.so" "$here"/program/kernel/*.c -lm
  export PK2K="$t/pk2k.so"
fi
"${PYTHON:-python3}" -B "$here/program/write_sides.py" "$1" "$2"
