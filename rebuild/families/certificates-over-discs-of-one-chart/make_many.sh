#!/bin/bash
# make_many.sh NAMES OUT [N] : the texts of all modules named in the file NAMES (one a line), on N processes (not given: all processors). The files of a disc are written together: its certificate is computed once; make.sh computes it again for each file
set -eu; n=$(realpath "$1"); o=$(realpath -m "$2"); cd "$(dirname "$0")"; mkdir -p "$o"
if [ ! -x program/disc ]; then      # as in make.sh
  t=program/disc.$$; gcc -O2 -w program/disc.c -o "$t" -lm; DISC="$PWD/$t" python3 -I -B program/fill.py --test || { rm -f "$t"; exit 3; }; mv "$t" program/disc
fi
exec python3 -I -B program/make_many.py "$n" "$o" "${3:-$(nproc)}"
