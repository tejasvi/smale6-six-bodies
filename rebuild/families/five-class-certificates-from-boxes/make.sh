#!/bin/bash
# bash make.sh MODULE OUT      the Lean text of MODULE, written to OUT/<its path>.lean
# PYTHON names the python to use (default python3); files with certificates need numpy and mpmath, the others only the standard library
set -eu; mkdir -p "$2"; O=$(cd "$2" && pwd); cd "$(dirname "$0")"; export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1; P="${PYTHON:-python3} -I -B"
if [[ "$1" == R1EW1.GF.* ]]; then $P program/layers.py data "$1" "$O"
elif [[ "$1" =~ ^R1[A-Za-z0-9]+\.T[0-9][0-9A-Z]*\.(C[0-9]+|Tree)$ || "$1" =~ ^R1[A-Za-z0-9]+\.TE[0-9A-Z]*\.(C[0-9]+|Tree)$ ]]; then $P program/leaves.py data "$1" "$O"
else $P program/fill.py data/others "$1" "$O"; fi
