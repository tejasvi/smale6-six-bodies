#!/bin/bash
# bash make.sh MODULE OUT                      the Lean text of MODULE below OUT, and of the other half of the same ten cells
# bash make.sh --list TAG OUT [SHARD NUMBER]   all files of one list
# Needs python3 with numpy (PYTHON=.. names another one) and a C compiler (CC=..).  CELL_LIB=DIR keeps the four compiled C programs for the next call.
set -eu
D=$(cd "$(dirname "$0")" && pwd)
L=${CELL_LIB:-}
if [ -z "$L" ]; then L=$(mktemp -d); trap 'rm -r "$L"' EXIT; fi
mkdir -p "$L"
for v in 1 2 3; do [ -s "$L/pk2k_v$v.so" ] || ${CC:-gcc} -O3 -march=x86-64-v3 -shared -fPIC -o "$L/pk2k_v$v.so" "$D/program/kit/pk2k_v$v.c"; done
[ -s "$L/product.so" ] || ${CC:-gcc} -O3 -mfma -ffp-contract=off -shared -fPIC -o "$L/product.so" "$D/program/kit/product.c" -lm
# The kinds a and b of last digits (README.md) need a processor with AVX-512: without it the files are written all the same, a sentence and code 3 say so.
W=0
env -u NPY_DISABLE_CPU_FEATURES -u OPENBLAS_CORETYPE "${PYTHON:-python3}" -c '
import sys
try: from numpy._core._multiarray_umath import __cpu_features__ as f
except ImportError: from numpy.core._multiarray_umath import __cpu_features__ as f
sys.exit(0 if f.get("X86_V4", f.get("AVX512_SKX")) else 3)' || W=$?
CELL_LIB=$L OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 "${PYTHON:-python3}" "$D/program/make_cell.py" "$@"
[ "$W" != 3 ] || { echo "make.sh: written, but this processor has no AVX-512: files of the kinds a and b have other last digits here, and another SHA-256 than in NEUTRAL_SUMS.tsv.zst; those of the kind c are right (README.md)." >&2; exit 3; }
