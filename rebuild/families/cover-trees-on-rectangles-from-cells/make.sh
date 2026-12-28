#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/MODULE.lean ; needs Python 3 with numpy (PYTHON=... names another one)
set -eu
exec "${PYTHON:-python3}" -I -B "$(cd "$(dirname "$0")" && pwd)/program/write_text.py" "$1" "$2"
