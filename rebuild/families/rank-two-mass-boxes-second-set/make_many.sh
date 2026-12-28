#!/bin/bash
# bash make_many.sh NAMES OUT [LANES]   NAMES: a file with one module name a line; writes all these files. Each tree is searched once, LANES searches at the same time (not given: one a processor)
set -eu
python3 -I -B "$(dirname "$0")/program/trees.py" --many "$1" "$2" "${3:-$(env -u OMP_NUM_THREADS nproc)}"
