#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE at OUT/<its path>.lean
# bash make.sh all OUT LANES   writes all 1,245 texts, up to five certificates at the same time
# Needs python3 with the package python-flint (README.md); reads only this folder.
set -eu
H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd)
if [ "$1" = all ]; then exec "${PYTHON:-python3}" -I -B "$H/program/make_files.py" all "$O" "${3:-1}"; else exec "${PYTHON:-python3}" -I -B "$H/program/make_files.py" one "$1" "$O"; fi
