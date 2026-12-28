#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE below OUT. A number file (..RecV1) needs python3 with numpy, python-flint and mpmath and a C compiler; any other file needs python3 only
# make.sh all OUT: all 22,146 files that are not number files
# PYTHON names another python; PROCESSES and RECORD_LIB: see program/record.py
set -eu; out=$(realpath -m "$2"); cd "$(dirname "$0")"
case $1 in *RecV1) exec "${PYTHON:-python3}" -I -B program/record.py "$1" "$out";; *) exec "${PYTHON:-python3}" -I -B program/fill.py data/short "$1" "$out";; esac
