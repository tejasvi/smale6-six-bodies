#!/bin/bash
# bash make_many.sh NAMES OUT: NAMES = a file with one module name a line; writes every box that is named, as many side by side as there are processors.  A name that is not in this folder is told at the end, with code 1
set -eu; n=$(tr -d '\r' < "$1"); mkdir -p "$2"; o=$(realpath "$2"); cd "$(dirname "$0")"; export o
printf '%s\n' "$n" | sed -n 's/^ZF4\.\(F4[ab][0-9][0-9]\)\..*/\1/p' | sort -u | xargs -r -P "$(env -u OMP_NUM_THREADS nproc)" -I{} python3 -B program/write_box.py data "$o" {}
printf '%s\n' "$n" | { bad=0; while read -r m r; do [ -z "$m" ] || [ -s "$o/${m//.//}.lean" ] || { echo "not written: $m" >&2; bad=1; }; done; exit $bad; }
