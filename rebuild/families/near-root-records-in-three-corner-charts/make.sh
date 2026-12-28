#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean
# PYTHON = a Python 3 with numpy and python-flint (default python3); PROCESSES = how many processes one record file may use (default 1); the text does not depend on it
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd)
exec "${PYTHON:-python3}" -I -B "$H/program/make.py" "$1" "$O"
