#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE, written to OUT/<path of the module>.lean (needs a C++17 compiler, zstd, python3)
set -eu; m=$1; o=$(realpath -m "$2"); cd "$(dirname "$0")"
if [ ! -x program/pieces ]; then      # first call: compile under a name of its own, write the samples again as a test, then rename; calls side by side do no harm
  v=; if grep -q -w fma /proc/cpuinfo && grep -q -w avx2 /proc/cpuinfo; then v=-march=x86-64-v3; fi      # without a fused step the C library's fma gives the same digits, slowly
  t=program/pieces.$$; "${CXX:-g++}" -O3 $v -std=c++17 -ffp-contract=off -o "$t" program/pieces.cpp; PIECES="$PWD/$t" python3 -I -B program/fill.py --test || { rm -f "$t"; exit 3; }; mv "$t" program/pieces
fi
exec python3 -I -B program/fill.py "$m" "$o"
