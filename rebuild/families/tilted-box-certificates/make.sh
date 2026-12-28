#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE at OUT/<its path>.lean (Python 3, zstd, g++)
[ $# = 2 ] || { echo "make.sh MODULE OUT"; exit 2; }
o=$(realpath -m "$2"); cd "$(dirname "$0")" && exec python3 -B program/make_text.py "$1" "$o"
