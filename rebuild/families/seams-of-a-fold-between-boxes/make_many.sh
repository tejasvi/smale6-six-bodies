#!/bin/bash
# make_many.sh NAMES OUT [N] : the texts of all modules named in the file NAMES (one a line), on N processes (not given: all processors)
set -eu; n=$(realpath "$1"); o=$(realpath -m "$2"); cd "$(dirname "$0")"; mkdir -p "$o"
if [ ! -x program/seams ]; then      # as in make.sh
  t=program/seams.$$; gcc -O2 -w program/seams.c -o "$t" -lflint -lgmp -lm; SEAMS="$PWD/$t" python3 -I -B program/fill.py --test || { rm -f "$t"; exit 3; }; mv "$t" program/seams
fi
exec python3 -I -B program/make_many.py "$n" "$o" "${3:-$(nproc)}"
