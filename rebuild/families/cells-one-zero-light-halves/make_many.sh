#!/bin/bash
# bash make_many.sh NAMES OUT [PROCESSES]      the texts of all modules named in the file NAMES (one a line) below OUT; as many processes as there are processors if nothing is said
# Needs the same as make.sh and compiles the two C programs once.
set -eu
D=$(cd "$(dirname "$0")" && pwd)
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 exec "${PYTHON:-python3}" "$D/program/cells.py" --many "$1" "$2" "${3:-$(nproc)}"
