#!/bin/bash
# make_many.sh NAMES OUT [PROCESSES]: the same for every module named in NAMES (one a line)
set -eu
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; python3 -I -B "$H/program/lay.py" "$1" "$2" "${3:-$(env -u OMP_NUM_THREADS nproc)}"
