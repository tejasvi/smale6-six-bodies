#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/MODULE.lean ; needs Python 3.8 or later and nothing else (PYTHON=... names another one); with the package gmpy2 it is several times faster
set -eu
exec "${PYTHON:-python3}" -B "$(cd "$(dirname "$0")" && pwd)/program/texts.py" "$1" "$2"
