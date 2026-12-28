#!/bin/bash
# bash make.sh MODULE OUT      the Lean text of MODULE, written to OUT/<its path>.lean
# Needs gcc (or CC=..), a processor with AVX2, and python3 (or PYTHON=..) with numpy 2.5.5, mpmath, python-flint and gmpy2. Versions: README.md
set -eu; H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
C="${CC:-gcc} -O3 -march=x86-64-v3 -ffp-contract=off -shared -fPIC"
$C -o "$T/newton.so" "$H/program/newton.c" -lm; for d in 6 10; do $C -DDEG=$d -o "$T/exact$d.so" "$H/program/exact.c"; done
# the same last digits on every such processor: one fixed kernel of OpenBLAS, no instructions beyond AVX2 in numpy, one thread
export OPENBLAS_CORETYPE=Haswell NPY_DISABLE_CPU_FEATURES="X86_V4 AVX512_ICL AVX512_SPR" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
"${PYTHON:-python3}" -B "$H/program/cells.py" "$T" "$O" "$1"
