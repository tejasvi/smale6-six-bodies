#!/bin/bash
# make_many.sh NAMES OUT [N] : the texts of all modules named in the file NAMES (one a line), on N processes (not given: all processors). Every tree is computed once for all files that need it; make.sh computes it again for each file
set -eu; n=$(realpath "$1"); o=$(realpath -m "$2"); cd "$(dirname "$0")"; mkdir -p "$o"
if [ ! -x program/leaf_emit ]; then      # as in make.sh
  t=program/leaf_emit.$$; gcc -O3 -march=x86-64-v3 -w program/leaf_emit.c -o "$t" -lflint -lgmp -lm; LEAF_EMIT="$PWD/$t" python3 -I -B program/fill.py --test || { rm -f "$t"; exit 3; }; mv "$t" program/leaf_emit
fi
exec python3 -I -B program/make_many.py "$n" "$o" "${3:-$(nproc)}"
