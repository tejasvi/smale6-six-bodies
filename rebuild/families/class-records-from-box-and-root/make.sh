#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean
# PYTHON = a Python with numpy, python-flint and mpmath (default python3); PROCESSES = how many processes (default 8);
# ALL=1 = the short files of the same box are written beside it
set -eu; out=$(realpath -m "$2"); cd "$(dirname "$0")"; exec "${PYTHON:-python3}" -I -B program/record.py "$1" "$out"
