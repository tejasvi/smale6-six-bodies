#!/bin/bash
# bash make.sh MODULE OUT: the Lean text of MODULE at OUT/<path>.lean. Needs Python 3 with numpy 2.5.3 and python-flint (PYTHON=... names another interpreter; PROCESSES=... how many at a time).
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd); export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
# 67 texts lie in data/stored: the program gives them with other last digits (see README.md)
[ ! -e "$H/data/stored/$1.lean.xz" ] || exec "${PYTHON:-python3}" "$H/program/stored.py" "$H/data/stored/$1.lean.xz" "$O" "$1"
# two small C programs do the arithmetic, with the last digits of the processors on which the files were made, whatever the processor here is; that needs a C compiler.
# Who makes many files sets COMPILED=FOLDER: they are compiled once and stay there.
W=${COMPILED:-$(mktemp -d)}; mkdir -p "$W"; W=$(cd "$W" && pwd); [ -n "${COMPILED:-}" ] || trap 'rm -r -- "$W"' EXIT; export SAME_LIB="$W/fixed_linear.so"
( ! command -v flock > /dev/null || flock 9; [ -e "$W/compiled" ] || { command -v cc > /dev/null && cc -O2 -ffp-contract=off -shared -fPIC -o "$SAME_LIB" "$H/program/fixed_linear.c" -lm 2> /dev/null && "${PYTHON:-python3}" "$H/program/lib/fast_build.py" "$H/program/lib" "$W" 8 10 > /dev/null || echo "no C compiler: slower, and the last digits may come out otherwise" >&2; touch "$W/compiled"; } ) 9> "$W/lock"
P=make.py; case "$1" in *.KW.*) P=make_w.py;; MMOK1B.KB.*) P=make_outer.py;; *.KL.*) P=make_low.py;; esac          # the four tubes in the chart W, the boxes at the outer edge and those in the chart of small T have a program of their own
"${PYTHON:-python3}" "$H/program/$P" "$1" "$O"
