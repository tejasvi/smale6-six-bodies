#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/MODULE.lean (and the other files of its strip beside it)
# bash make.sh --all OUT [LANES]   writes all 261,071 texts, 3.3 GB (LANES processes, 8 without a word)
# bash make.sh --names             prints the names of all modules that the program writes, one a line
# Needs Linux on an x86-64 processor with AVX2, Python 3 with numpy 2.5.3, a C compiler (cc, gcc, clang or leanc, which comes with Lean). Another Python: PYTHON=/path/to/python3
set -eu; D=$(cd "$(dirname "$0")" && pwd); P=${PYTHON:-python3}; T=$D/data/strips.tsv; L=
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1; unset OPENBLAS_CORETYPE OPENBLAS_L2_SIZE NPY_DISABLE_CPU_FEATURES
digits() {   # hypot and the complex square root with the last digits of glibc 2.43, laid in front of the C library that is there
  "$P" -c 'import sys
from numpy._core._multiarray_umath import __cpu_features__ as f
sys.exit(0 if f.get("AVX2") and f.get("FMA3") else 1)' || { echo "this processor has no AVX2 and FMA (or numpy 2 is missing): the last digits would differ, nothing written"; exit 3; }
  for c in "${CC:-}" cc gcc clang leanc; do if [ -n "$c" ] && command -v "$c" > /dev/null; then X=$(mktemp -d); trap 'rm -rf "$X"' EXIT
    "$c" -O2 -march=x86-64 -mtune=generic -ffp-contract=off -fPIC -shared -nostdlib -fvisibility=default -o "$X/same_digits.so" "$D/program/same_digits.c"; L=$X/same_digits.so      # leanc hides all names without -fvisibility=default
    [ "$(LD_PRELOAD=$L "$P" -c 'print(abs(17+27j).hex())')" = 0x1.fe7f6f939a553p+4 ] || { echo "same_digits.c, built with $c, has no effect on $P: the last digits would differ"; exit 1; }; return; fi; done
  echo "no C compiler: cc, gcc, clang or leanc, which comes with Lean"; exit 1; }
strips() { LD_PRELOAD=$L "$P" "$D/program/strips.py" "$@"; }
case "${1:-}" in
--names) awk -F'\t' '{n = split($12, f, " "); for (i = 1; i <= n; i++) print "HRPar_" $1 "_" f[i]}' "$T";;
--all) digits; strips --all "$T" "$2" "${3:-8}";;
"") sed -n '2,5p' "$0"; exit 1;;
*) digits; strips "$T" "$1" "$2";;
esac
