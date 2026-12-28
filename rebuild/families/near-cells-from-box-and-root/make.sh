#!/bin/bash
# bash make.sh MODULE OUT              writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh all OUT [GROUP ..]      writes every text, or those of the named groups (the first two parts of a name, for instance NPAMM1.PHN1W3); LANES=8 in the environment: eight processes
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
exec "${PYTHON:-python3}" -B "$(dirname "$0")/program/write.py" "$@"
