#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE, and other files of the box it belongs to, below OUT (needs python3; for a number file also numpy, python-flint, sympy, mpmath and a C compiler)
# PYTHON names another python; PROCESSES and RECORD_LIB: see program/record.py
set -eu; out=$(realpath -m "$2"); cd "$(dirname "$0")"; exec "${PYTHON:-python3}" -I -B program/record.py "$1" "$out"
