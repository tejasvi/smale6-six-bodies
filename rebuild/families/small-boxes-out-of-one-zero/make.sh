#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh --all OUT [LANES]   writes the texts of all modules of this folder
# PYTHON=... names another Python 3 with numpy
set -eu
exec "${PYTHON:-python3}" -B "$(dirname "$0")/program/make.py" "$@"
