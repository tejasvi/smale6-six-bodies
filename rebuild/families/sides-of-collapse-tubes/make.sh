#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean
# The certified tubes from which MODULE starts are read out of a module of another family (INPUTS.tsv); its text must lie at OUT/<its path>.lean before, and its name is said when it is missing.
# PYTHON=/path/to/python3 chooses the interpreter (3.12 or later, with numpy), CC the C compiler. Code 3 at the end: the file is written, but its SHA-256 is not that of the published text (data/sums.xz).
set -eu
mkdir -p "$2"; out=$(cd "$2" && pwd); cd "$(dirname "$0")"; PY="${PYTHON:-python3}"; C="${CC:-cc}"
"$PY" -c 'import numpy, math; math.sumprod' 2> /dev/null || { echo "the program needs Python 3.12 or later with numpy; PYTHON=... chooses the interpreter" >&2; exit 2; }
command -v "$C" > /dev/null || { echo "the program needs a C compiler; CC=... chooses it" >&2; exit 2; }
W=$(mktemp -d); trap 'rm -r "$W"' EXIT; N="-march=native"; echo 'int x;' > "$W/x.c"; "$C" $N -c -o "$W/x.o" "$W/x.c" 2> /dev/null || N=""
for f in product fixed_solve equations rowtest; do "$C" -O3 $N -ffp-contract=off -fPIC -shared -o "$W/$f.so" "program/kernels/$f.c" -lm; done
"$C" -O2 -ffp-contract=off -fPIC -shared -o "$W/same_digits.so" program/kernels/same_digits.c -lm
export KERNELS="$W" FIT_MATRICES="$PWD/data/fit_matrices.txt.xz" LD_PRELOAD="$W/same_digits.so"
"$PY" -B program/one.py "$1" "$out"
