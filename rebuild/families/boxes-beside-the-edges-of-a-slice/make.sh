#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE to OUT/MODULE.lean        (PYTHON=... names another Python 3)
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/write.py" "$1" "$2"
