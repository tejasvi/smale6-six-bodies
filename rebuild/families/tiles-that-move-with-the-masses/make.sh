#!/bin/bash
# bash make.sh MODULE OUT: the Lean text of MODULE (MmwT_<place>_c<number>) at OUT/MODULE.lean.   bash make.sh LIST OUT: the texts of all names in the file LIST (one a line; PROCESSES=<n> parts at a time).
# Needs Python 3.13 or later with numpy 2 (PYTHON=... names another interpreter). With a C compiler Newton's steps are computed in C: the same numbers, five times faster. Who calls this many times sets COMPILED=FOLDER: it is compiled once and stays there.
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd)
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
W=${COMPILED:-$(mktemp -d)}; mkdir -p "$W"; W=$(cd "$W" && pwd); [ -n "${COMPILED:-}" ] || trap 'rm -r -- "$W"' EXIT
( ! command -v flock > /dev/null || flock 9; [ -e "$W/compiled" ] || { ! command -v cc > /dev/null || cc -O3 -march=native -ffp-contract=off -shared -fPIC -o "$W/newton.so" "$H/program/newton.c" -lm 2> /dev/null; touch "$W/compiled"; } ) 9> "$W/lock"
[ ! -e "$W/newton.so" ] || export NEWTON="$W/newton.so"
"${PYTHON:-python3}" "$H/program/make.py" "$1" "$O"
