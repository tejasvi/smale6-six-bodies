#!/bin/bash
# bash make.sh MODULE OUT              writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh all OUT [LAYER ..]      writes every text, or those of the named layers (the first two parts of a name, for instance NPMPP2.FCM); LANES=8 in the environment: eight processes
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
exec "${PYTHON:-python3}" -B "$(dirname "$0")/program/write.py" "$@"
