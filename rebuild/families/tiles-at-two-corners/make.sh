#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE to OUT/MODULE.lean ; PYTHON=<another python> if python3 has no mpmath (README.md)
exec "${PYTHON:-python3}" -I -B "$(dirname "${BASH_SOURCE[0]}")/program/make.py" "$1" "$2"
