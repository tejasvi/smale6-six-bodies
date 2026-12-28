#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE below OUT. Needs python3 and a C compiler, nothing else (set PYTHON to use another python).
set -eu; H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
exec "${PYTHON:-python3}" -B "$H/program/make_file.py" "$1" "$2"
