#!/bin/bash
# bash make.sh MODULE OUT: the Lean text of MODULE at OUT/<path>.lean, with all other files of the same box. Needs Python 3 with numpy 2.5.3, mpmath 1.3.0 and python-flint 0.9.0 (PYTHON=... names another interpreter).
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd); export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
# two small C programs: the arithmetic of the tests in whole numbers (the same numbers as Python gives, much faster), and the small systems of equations with the last digits of the processors on
# which the files were made, whatever the processor here is. That needs a C compiler. Who makes many boxes sets COMPILED=FOLDER: the programs are compiled once and stay there.
W=${COMPILED:-$(mktemp -d)}; mkdir -p "$W"; W=$(cd "$W" && pwd); [ -n "${COMPILED:-}" ] || trap 'rm -r -- "$W"' EXIT; export SAME_LIB="$W/fixed_linear.so" TAYLOR="$W/taylor.so"
( ! command -v flock > /dev/null || flock 9; [ -e "$W/compiled" ] || { command -v cc > /dev/null && cc -O2 -ffp-contract=off -shared -fPIC -o "$SAME_LIB" "$H/program/fixed_linear.c" -lm 2> /dev/null && cc -O3 -march=native -shared -fPIC -o "$TAYLOR" "$H/program/taylor.c" 2> /dev/null || echo "no C compiler: ten times slower, and the last digits may come out otherwise" >&2; touch "$W/compiled"; } ) 9> "$W/lock"
"${PYTHON:-python3}" "$H/program/make.py" "$1" "$O"
