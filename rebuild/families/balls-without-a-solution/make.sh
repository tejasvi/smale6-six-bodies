#!/bin/bash
# bash make.sh MODULE OUT        writes the Lean text of MODULE to OUT/<its path>.lean, with the other files of the same ball beside it
# bash make.sh all OUT LANES     all files;   bash make.sh @LIST OUT LANES     the modules of the file LIST, one a line
# needs python3 with numpy and sympy; PYTHON names another interpreter
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$(readlink -f "$0")")/program/make_texts.py" "$@"
