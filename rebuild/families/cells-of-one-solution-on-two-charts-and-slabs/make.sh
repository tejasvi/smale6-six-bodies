#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE to OUT/<its path>.lean (needs python3, zstd and, for a text with cells, a C++ compiler; CELLS=/path/of/the/compiled/program saves the compiling)
here=$(dirname "$(readlink -f "$0")")
exec "${PYTHON:-python3}" -B "$here/program/write_text.py" "$here/data" "$1" "$2"
