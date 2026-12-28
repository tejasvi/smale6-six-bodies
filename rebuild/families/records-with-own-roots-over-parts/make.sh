#!/bin/bash
# bash make.sh MODULE OUT      the Lean text of MODULE, written to OUT/<its path>.lean      (MODULE may be list:FILE, one name a line: faster for many)
# Needs gcc (or CC=..), a processor with AVX2, and python3 (or PYTHON=..) with numpy 2.5.5, mpmath and python-flint. Versions: README.md
set -eu; H=$(cd "$(dirname "$0")" && pwd); M=$1; case $M in list:/*) ;; list:*) M=list:$PWD/${M#list:};; esac; mkdir -p "$2"; O=$(cd "$2" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
for p in newton exact sharp; do "${CC:-gcc}" -O3 -march=x86-64-v3 -ffp-contract=off -fno-trapping-math -shared -fPIC -o "$T/$p.so" "$H/program/$p.c" -lm; done
# the same last digits on every such processor: one fixed kernel of OpenBLAS, no instructions beyond AVX2 in numpy, one thread
export OPENBLAS_CORETYPE=Haswell NPY_DISABLE_CPU_FEATURES="X86_V4 AVX512_ICL AVX512_SPR" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
"${PYTHON:-python3}" -B "$H/program/texts.py" "$T" "$O" "$M"
