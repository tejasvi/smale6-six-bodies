#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean
# PYTHON = a Python with numpy 2.5.3, python-flint 0.9.0, sympy 1.14.0 and mpmath 1.3.0 (default python3); PROCESSES = how many processes (default 4); see program/number_file.py
set -eu; out=$(realpath -m "$2"); cd "$(dirname "$0")"; exec "${PYTHON:-python3}" -B program/number_file.py "$1" "$out"
