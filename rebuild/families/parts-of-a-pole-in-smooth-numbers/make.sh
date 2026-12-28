#!/bin/bash
# bash make.sh MODULE OUT              writes the Lean text of MODULE into the folder OUT, below the path of its name
# bash make.sh --part MODULE OUT [N]   writes the base file and all files of the part to which MODULE belongs, with N processes
# bash make.sh --list                  the names of all 148,576 modules
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
exec "${PYTHON:-python3}" -B "$(dirname "$0")/program/make.py" "$@"
