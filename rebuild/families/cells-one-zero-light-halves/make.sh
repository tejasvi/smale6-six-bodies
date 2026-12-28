#!/bin/bash
# bash make.sh MODULE OUT                 the Lean text of MODULE below OUT
# bash make.sh --list LIST OUT [K N]      all files of one list (part K of N, K from 0)
# Needs python3 (3.10 or later) with numpy (PYTHON=.. names another one) and a C compiler (CC=..).  CELL_LIB=FILE keeps the two compiled C programs for the next call.
set -eu
D=$(cd "$(dirname "$0")" && pwd)
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 exec "${PYTHON:-python3}" "$D/program/cells.py" "$@"
