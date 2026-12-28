#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE, written to OUT/<path of the module>.lean (needs gcc, FLINT 3, GMP, zstd, python3)
set -eu; o=$(realpath -m "$2"); cd "$(dirname "$0")"
if [ ! -x program/strip_emit ]; then      # first call: compile under a name of its own, write the samples again as a test, then rename; calls side by side do no harm
  t=program/strip_emit.$$; gcc -O3 -march=x86-64-v3 -w program/strip_emit.c -o "$t" -lflint -lgmp -lm; STRIP_EMIT="$PWD/$t" python3 -I -B program/make_box.py --test || { rm -f "$t"; exit 3; }; mv "$t" program/strip_emit
fi
exec python3 -I -B program/make_box.py "$1" "$o"
