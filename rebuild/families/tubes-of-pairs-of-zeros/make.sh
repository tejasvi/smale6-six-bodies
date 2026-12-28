#!/bin/bash
# bash make.sh MODULE OUT        writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh --tube NAME OUT   writes all modules of one tube, for instance HpH2TC.C9907r170g00
# PYTHON=... names another Python 3; from 3.13 on it is fast
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/make.py" "$@"
