#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean.  Needs python3, version 3.13 or later (see README.md);
# another python: PYTHON=/path/to/python3 bash make.sh MODULE OUT
set -e
here=$(cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -B "$here/program/write_module.py" "$1" "$2"
