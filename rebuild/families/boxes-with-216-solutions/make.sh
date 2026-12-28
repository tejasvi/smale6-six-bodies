#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean file of MODULE to OUT/<its path>.lean (one to two minutes)
# bash make.sh LIST OUT 64     writes every module named in the file LIST with 64 processes
# PYTHON=..: the interpreter; it needs numpy. A C compiler (cc, or CC=...) and zstd are needed too
set -eu -o pipefail
mkdir -p "$2"
out=$(cd "$2" && pwd)
what=$1; [ -f "$what" ] && what=$(readlink -f "$what")
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
"${PYTHON:-python3}" -c 'import numpy' 2> /dev/null || { echo "the program needs Python 3 with numpy; PYTHON=... chooses the interpreter" >&2; exit 2; }
w=$(mktemp -d)
if [ -n "${BOX_LIB:-}" ]; then cp "$BOX_LIB/same_digits.so" "$BOX_LIB/linear.so" "$BOX_LIB/product.so" "$w/"      # compiled before
else
  "${CC:-cc}" -O2 -ffp-contract=off -fPIC -shared -o "$w/same_digits.so" program/same_digits.c -lm || { echo "the program needs a C compiler; CC=... chooses one" >&2; exit 2; }
  for c in linear product; do
    "${CC:-cc}" -O3 -march=native -ffp-contract=off -fPIC -shared -o "$w/$c.so" program/$c.c -lm 2> /dev/null || "${CC:-cc}" -O3 -ffp-contract=off -fPIC -shared -o "$w/$c.so" program/$c.c -lm
  done
fi
export LD_PRELOAD="$w/same_digits.so" BOX_C="$w"      # |z| with the same last digits on every system; linear systems, inverses and exact products from the compiled files
"${PYTHON:-python3}" -B program/make_text.py "$what" "$out" ${3:+"$3"}
