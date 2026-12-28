#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE, written to OUT/<path of the module>.lean (needs gcc, FLINT 3, GMP, zstd, python3)
set -eu; m=$1; o=$(realpath -m "$2"); cd "$(dirname "$0")"
if [ ! -x program/seams ]; then      # first call: compile under a name of its own, write the samples again as a test, then rename; calls side by side do no harm
  t=program/seams.$$; gcc -O2 -w program/seams.c -o "$t" -lflint -lgmp -lm; SEAMS="$PWD/$t" python3 -I -B program/fill.py --test || { rm -f "$t"; exit 3; }; mv "$t" program/seams
fi
exec python3 -I -B program/fill.py "$m" "$o"
