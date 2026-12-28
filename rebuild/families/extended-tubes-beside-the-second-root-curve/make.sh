#!/bin/bash
# bash make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
CELLS_WORK="$work" python3 -B "$(dirname "$0")/program/cells.py" "$1" "$2"
