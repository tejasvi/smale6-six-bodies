#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE, and of the other modules of its box, below OUT.   make.sh --all OUT: all boxes, one process a box (WORKERS=n).   make.sh --boxes: the boxes with their numbers
# Needs python3 (3.12 or later) with the packages mpmath and python-flint (README.md).
set -eu
D=$(cd "$(dirname "$0")" && pwd)
export MPMATH_NOGMPY=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
exec "${PYTHON:-python3}" -B "$D/program/write_box.py" "$@"
