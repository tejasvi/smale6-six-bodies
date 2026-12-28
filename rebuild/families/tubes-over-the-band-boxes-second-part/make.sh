#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE into the folder OUT, under its module path
# bash make.sh all OUT      writes all files
# The files C143CHLH.B10P...D<n> need lists of tubes of another folder; their texts have to stand below OUT first (INPUTS.tsv, names/needs.tsv.zst).
# The first call that needs a tube compiles program/pieces.cpp (g++ or clang++, or CXX=..), once, into the folder for temporary files.
set -eu
H=$(cd "$(dirname "$0")" && pwd)
python3 -I -B "$H/program/write.py" "$1" "$2"
