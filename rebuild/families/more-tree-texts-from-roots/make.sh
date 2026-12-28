#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE, written to OUT/<path of the module>.lean (needs gcc, FLINT 3, GMP, zstd, python3)
set -eu; m=$1; o=$(realpath -m "$2"); cd "$(dirname "$0")"
if [ ! -x program/leaf_emit ]; then      # first call: compile under a name of its own, write the samples again as a test, then rename; calls side by side do no harm
  t=program/leaf_emit.$$; gcc -O3 -march=x86-64-v3 -w program/leaf_emit.c -o "$t" -lflint -lgmp -lm; LEAF_EMIT="$PWD/$t" python3 -I -B program/fill.py --test || { rm -f "$t"; exit 3; }; mv "$t" program/leaf_emit
fi
exec python3 -I -B program/fill.py "$m" "$o"
