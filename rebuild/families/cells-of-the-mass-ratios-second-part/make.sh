#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean.  Needs python3 without packages and a C compiler (see README.md);
# another python or compiler: PYTHON=/path/to/python3 CC=clang bash make.sh MODULE OUT
set -e
here=$(cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -B "$here/program/write_module.py" "$1" "$2"
