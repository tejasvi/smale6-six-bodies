#!/bin/bash
# bash make_many.sh NAMES OUT: NAMES = a file with one module name a line; writes all of them, as many start boxes side by side as there are processors
set -eu; n=$(readlink -f "$1"); o=$2; mkdir -p "$o"; o=$(readlink -f "$o"); cd "$(dirname "$0")"
exec python3 -B program/write_tube.py data "$o" -j "$(env -u OMP_NUM_THREADS nproc)" "@$n"
