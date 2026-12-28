#!/bin/bash
# make_many.sh NAMES OUT [N] : the texts of all modules named in the file NAMES (one a line), on N processes (not given: all processors)
set -eu; n=$(realpath "$1"); o=$(realpath -m "$2"); cd "$(dirname "$0")"; mkdir -p "$o"
if [ ! -x program/pieces ]; then      # as in make.sh
  v=; if grep -q -w fma /proc/cpuinfo && grep -q -w avx2 /proc/cpuinfo; then v=-march=x86-64-v3; fi
  t=program/pieces.$$; "${CXX:-g++}" -O3 $v -std=c++17 -ffp-contract=off -o "$t" program/pieces.cpp; PIECES="$PWD/$t" python3 -I -B program/fill.py --test || { rm -f "$t"; exit 3; }; mv "$t" program/pieces
fi
exec python3 -I -B program/make_many.py "$n" "$o" "${3:-$(nproc)}"
