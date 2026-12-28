#!/bin/bash
# bash make.sh MODULE OUT      the Lean text of MODULE, written to OUT/<its path>.lean
# Needs gcc (or CC=..), a processor with AVX2, and python3 (or PYTHON=..) with numpy and python-flint. Versions: README.md
grep -q -w avx2 /proc/cpuinfo || { echo 'this processor has no AVX2: the program cannot run here' >&2; exit 3; }
set -eu; H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
for p in newton exact; do "${CC:-gcc}" -O3 -march=x86-64-v3 -ffp-contract=off -shared -fPIC -o "$T/$p.so" "$H/program/$p.c" -lm; done
# the same last digits on every such processor: one fixed kernel of OpenBLAS, no instructions beyond AVX2 in numpy, one thread
export OPENBLAS_CORETYPE=Haswell NPY_DISABLE_CPU_FEATURES="X86_V4 AVX512_ICL AVX512_SPR" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
"${PYTHON:-python3}" -B "$H/program/records.py" "$T" "$O" "$1"
