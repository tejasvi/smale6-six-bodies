#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE (EPBT.SK<curve><p or m>.t<number>) to OUT/<its path>.lean
# make.sh all OUT [N] : writes all 12,575 texts, with N processes at once (1 if N is not given)
# needs python3 with numpy, and a C compiler (or the finished library of the C files, named by LIBRARY); reads only this folder
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); module=$1; mkdir -p "$2"; out=$(cd "$2" && pwd); n=${3:-1}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
library=${LIBRARY:-$out/.tools/library.so}; python=${PYTHON:-python3}
if [ ! -s "$library" ]; then
  mkdir -p "$out/.tools"; cc=${CC:-$(command -v cc || command -v gcc || command -v clang || true)}
  [ -n "$cc" ] || { echo "make.sh: a C compiler is needed (cc, gcc or clang)" >&2; exit 1; }
  build() { "$cc" -O3 "$@" -ffp-contract=off -shared -fPIC -o "$library.$$" "$here"/program/{row_norms,product,solves,equations}.c -lm; }
  build -march=native 2> /dev/null || build     # -ffp-contract=off: no step may be fused that is not written so
  mv "$library.$$" "$library"
fi
if [ "$module" = all ]; then "$python" "$here/program/make_text.py" --names | xargs -P "$n" -n 40 "$python" "$here/program/make_text.py" "$library" "$out"
else exec "$python" "$here/program/make_text.py" "$library" "$out" "$module"; fi
