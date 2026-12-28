#!/bin/bash
# bash make.sh MODULE OUT                      writes the Lean text of MODULE to OUT/<its path>.lean; the texts of its tubes have to stand below OUT (INPUTS.tsv)
# bash make.sh all OUT LANES [SUMS] [0]        writes all texts, holds them against a list of sums (module TAB SHA-256), with 0 keeps nothing
# needs python3 with numpy and a C compiler; NUMBERS=<compiled library> saves the compiling
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
if [ -z "${NUMBERS:-}" ]; then
  t=$(mktemp -d); trap 'rm -r "$t"' EXIT
  fused=; if grep -qsw fma /proc/cpuinfo; then fused=-mfma; fi   # the same bytes without it, some twenty times slower
  "${CC:-cc}" -O2 -ffp-contract=off $fused -shared -fPIC -o "$t/numbers.so" "$here"/program/c/*.c -lm
  export NUMBERS="$t/numbers.so"
fi
"${PYTHON:-python3}" -B "$here/program/write.py" "$@"
