#!/bin/bash
# bash make_many.sh NAMES OUT [LANES]     the texts of all modules in the file NAMES (one name a line), with LANES processes; the C part is compiled once
# the texts of their tubes have to stand below OUT (INPUTS.tsv); end code 1 = a name is not here, or a tube is missing; all others are written
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
if [ -z "${NUMBERS:-}" ]; then
  t=$(mktemp -d); trap 'rm -r "$t"' EXIT
  fused=; if grep -qsw fma /proc/cpuinfo; then fused=-mfma; fi   # the same bytes without it, some twenty times slower
  "${CC:-cc}" -O2 -ffp-contract=off $fused -shared -fPIC -o "$t/numbers.so" "$here"/program/c/*.c -lm
  export NUMBERS="$t/numbers.so"
fi
"${PYTHON:-python3}" -B "$here/program/write_names.py" "$1" "$2" "${3:-1}"
