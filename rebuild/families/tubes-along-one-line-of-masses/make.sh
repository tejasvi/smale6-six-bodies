#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE (and of the other files of its chain) below OUT. Needs python3 with numpy (set PYTHON to use another one).
set -eu; H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
exec "${PYTHON:-python3}" -B "$H/program/make_chain.py" "$1" "$2"
