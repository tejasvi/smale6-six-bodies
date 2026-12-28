#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE (NPPC1.c2.*, NPPC1.c3.*, NPPC1.c5.*) to OUT/<its path>.lean
# needs Python 3.11 or later with numpy (python3 in the PATH, or PYTHON=/path/to/python3) and a C compiler (cc, or CC=..)
set -eu
exec "${PYTHON:-python3}" -B "$(dirname "$0")/program/write.py" "$2" "$1"
