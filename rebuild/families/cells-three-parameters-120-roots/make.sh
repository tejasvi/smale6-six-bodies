#!/bin/bash
# bash make.sh MODULE OUT      writes the eight Lean texts of the cell that MODULE belongs to into the folder OUT
# needs a python3 with numpy: the first one in PATH, or the one that PYTHON names, for instance  PYTHON=/path/to/python3 bash make.sh ..
# further options (--plain, --steps N, --any-digits) and the list of cells (--list): see program/cells.py
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/cells.py" "$@"
