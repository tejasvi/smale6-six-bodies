#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/MODULE.lean
# bash make.sh --all OUT [LANES]   writes the texts of all modules of this folder, LANES groups side by side
# bash make.sh --names             prints the names of all modules
# PYTHON=... names another Python 3
set -eu
exec "${PYTHON:-python3}" -B "$(dirname "$0")/program/make.py" "$@"
