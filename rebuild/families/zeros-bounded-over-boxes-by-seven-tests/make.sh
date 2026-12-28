#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/MODULE.lean
# bash make.sh --group PREFIX OUT  writes all modules of one group, for instance H2PBWr4es00
# PYTHON=... names another Python 3; from 3.13 on it is fast
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/make.py" "$@"
