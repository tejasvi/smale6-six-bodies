#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean. Files ..RecV1 are computed (program/record.py: python3 with numpy and python-flint, and a C compiler), all others are filled into templates (program/fill.py)
# PYTHON names another python; PROCESSES and RECORD_LIB: see program/record.py
set -eu; out=$(realpath -m "$2"); cd "$(dirname "$0")"
case "$1" in *RecV1) exec "${PYTHON:-python3}" -I -B program/record.py "$1" "$out";; *) exec "${PYTHON:-python3}" -I -B program/fill.py data/short "$1" "$out";; esac
