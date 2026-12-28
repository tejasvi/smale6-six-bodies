#!/bin/bash
# bash make.sh MODULE OUT                      the Lean text of MODULE below OUT
# bash make.sh --run RUN OUT [SHARD NUMBER]    all files of one run
# Needs python3 with numpy (PYTHON=.. names another one) and a C compiler (CC=..).  CELL_LIB=DIR keeps the two compiled C programs for the next call.
set -eu
D=$(cd "$(dirname "$0")" && pwd)
L=${CELL_LIB:-}
if [ -z "$L" ]; then L=$(mktemp -d); trap 'rm -r "$L"' EXIT; fi
mkdir -p "$L"
[ -s "$L/pk2k_v1.so" ] || ${CC:-gcc} -O3 -march=x86-64-v3 -shared -fPIC -o "$L/pk2k_v1.so" "$D/program/kit/pk2k_v1.c"
[ -s "$L/product.so" ] || ${CC:-gcc} -O3 -mfma -ffp-contract=off -shared -fPIC -o "$L/product.so" "$D/program/kit/product.c" -lm
CELL_LIB=$L OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 "${PYTHON:-python3}" "$D/program/make_light.py" "$@"
