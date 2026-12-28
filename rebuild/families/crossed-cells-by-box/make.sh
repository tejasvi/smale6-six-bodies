#!/bin/bash
# bash make.sh MODULE OUT      writes all Lean texts of the cell that MODULE belongs to into the folder OUT
# the list of cells (--list): see program/cells.py
set -eu
exec python3 -I -B "$(dirname "$0")/program/cells.py" "$@"
