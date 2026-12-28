#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE to OUT/<its path>.lean, and with it the other nine texts of the same box (some 40 seconds on one processor)
# needs Python 3 with its standard library (python3 in the PATH, or PYTHON=/path/to/python3) and a C compiler (cc, or CC=...)
set -eu
H=$(cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -B "$H/program/make_text.py" "$1" "$2"
