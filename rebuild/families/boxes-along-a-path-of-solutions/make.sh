#!/bin/bash
# bash make.sh MODULE OUT: the Lean text of MODULE at OUT/<path>.lean, with the other texts of the same path. Needs Python 3 with python-flint (PYTHON=... names another interpreter).
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd); export OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
exec "${PYTHON:-python3}" "$H/program/make.py" "$1" "$O"
