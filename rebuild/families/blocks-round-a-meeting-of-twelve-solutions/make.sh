#!/bin/bash
# bash make.sh MODULE OUT: the Lean files of the block to which MODULE belongs, at OUT/GrpData_<block>*.lean.   bash make.sh LIST OUT: the blocks of all names in the file LIST (one a line; PROCESSES=<n> at a time).
# Needs Python 3.13 or later with numpy 2.5.5 and gmpy2 2.3.2 (PYTHON=... names another interpreter). The settings below make the digits the same on every processor.
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd)
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_CORETYPE=Haswell NPY_DISABLE_CPU_FEATURES="X86_V4 AVX512_ICL AVX512_SPR" PYTHONDONTWRITEBYTECODE=1
# with a C compiler: the Newton steps in C (the same numbers, much faster), and the length and the square root of a complex number with the last digits of
# glibc 2.41, which our texts have; newer C libraries (since 2.43) give others. Who calls this many times sets COMPILED=FOLDER: they are compiled once and stay there.
W=${COMPILED:-$(mktemp -d)}; mkdir -p "$W"; W=$(cd "$W" && pwd); [ -n "${COMPILED:-}" ] || trap 'rm -r -- "$W"' EXIT
( ! command -v flock > /dev/null || flock 9; [ -e "$W/compiled" ] || { if command -v cc > /dev/null; then cc -O2 -march=x86-64 -mtune=generic -ffp-contract=off -fPIC -shared -o "$W/same_digits.so" "$H/program/same_digits_241.c" -lm 2> /dev/null
  cc -O3 -march=native -ffp-contract=off -shared -fPIC -o "$W/newton.so" "$H/program/newton.c" -lm 2> /dev/null; else echo "no C compiler: slower, and with a C library newer than glibc 2.41 some last digits differ" >&2; fi; touch "$W/compiled"; } ) 9> "$W/lock"
[ ! -e "$W/newton.so" ] || export NEWTON="$W/newton.so"; L=; [ ! -e "$W/same_digits.so" ] || L="$W/same_digits.so"
LD_PRELOAD=$L "${PYTHON:-python3}" "$H/program/make.py" "$1" "$O"
