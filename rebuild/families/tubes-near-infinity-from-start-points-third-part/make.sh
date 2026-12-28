#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE into the folder OUT, under its module path
# bash make.sh all OUT      writes all files
# The first call compiles program/pieces.cpp (g++ or clang++, or CXX=..), once, into the folder for temporary files.
set -eu
H=$(cd "$(dirname "$0")" && pwd)
python3 -I -B "$H/program/write.py" "$1" "$2"
