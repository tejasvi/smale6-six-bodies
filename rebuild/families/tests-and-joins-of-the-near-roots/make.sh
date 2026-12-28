#!/bin/bash
# bash make.sh MODULE OUT: the Lean text of MODULE at OUT/<path>.lean.   bash make.sh LIST OUT: the texts of all names in the file LIST (one a line). Needs Python 3 and nothing else (PYTHON=... names another interpreter).
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd); export PYTHONDONTWRITEBYTECODE=1
"${PYTHON:-python3}" "$H/program/make.py" "$1" "$O"
