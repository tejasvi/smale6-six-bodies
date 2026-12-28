#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE (Diag2D_*) to OUT/MODULE.lean; Python 3.8 or later, nothing else
set -eu
exec python3 -I -B "$(dirname "$0")/program/sheet_text.py" "$1" "$2"
