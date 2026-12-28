#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh all OUT      writes every text of data/leaves.tsv (35,203 files, 1 to 10 seconds each)
# needs Python 3 with mpmath 1.3.0: python3 in the PATH, or PYTHON=/path/to/python3
set -eu
H=$(cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -I -B "$H/program/make_text.py" "$1" "$2"
