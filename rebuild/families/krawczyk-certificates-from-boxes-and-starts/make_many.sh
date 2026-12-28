#!/bin/bash
# bash make_many.sh NAMES OUT LANES: the same as make.sh for many modules at once; NAMES = a file with one module name a line, or the word all; LANES = number of processes
set -eu
n=$1; [ "$n" = all ] || n=$(readlink -f "$n"); mkdir -p "$2"; o=$(readlink -f "$2")
cd "$(dirname "$0")"
bash program/compile.sh
exec "${PYTHON:-python3}" -B program/write_text.py --many "$n" "$o" "${3:-1}"
