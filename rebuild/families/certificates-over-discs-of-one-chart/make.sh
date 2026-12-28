#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE, written to OUT/<path of the module>.lean (needs gcc on a processor of the x86-64 kind, zstd, python3)
set -eu; m=$1; o=$(realpath -m "$2"); cd "$(dirname "$0")"
if [ ! -x program/disc ]; then      # first call: compile under a name of its own, write the samples again as a test, then rename; calls side by side do no harm
  t=program/disc.$$; gcc -O2 -w program/disc.c -o "$t" -lm; DISC="$PWD/$t" python3 -I -B program/fill.py --test || { rm -f "$t"; exit 3; }; mv "$t" program/disc
fi
exec python3 -I -B program/fill.py "$m" "$o"
