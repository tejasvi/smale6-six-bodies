#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean (Python 3, gcc and g++, an x86-64 processor with AVX2)
[ $# = 2 ] || { echo "make.sh MODULE OUT" >&2; exit 2; }
o=$(realpath -m "$2"); exec "${PYTHON:-python3}" -I -B "$(dirname "$(realpath "${BASH_SOURCE[0]}")")/program/make_text.py" "$1" "$o"
