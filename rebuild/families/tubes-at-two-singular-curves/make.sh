#!/bin/bash
# bash make.sh NAME OUT          the file NAME (for example C2R.R_C2s50Ap2p10), written below OUT
# bash make.sh @LIST OUT LANES   the names in the file LIST, LANES of them at a time
# bash make.sh all OUT LANES     all files
# Every text is held against its SHA-256 in data/sums.tsv; the last line counts them, and the exit code is 0 only if all are right.
# Needs python3 with numpy and a C compiler.  PYTHON and CC name others; ENGINE names a compiled engine.c and inverse.c.
set -eu
[ $# -ge 2 ] || { sed -n 's/^# //p' "$0"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$2"
if [ -z "${ENGINE:-}" ]; then
    CC=${CC:-gcc}
    command -v "$CC" > /dev/null || { echo "make.sh: no C compiler ($CC); set CC, or ENGINE"; exit 3; }
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    export ENGINE="$work/engine.so"
    "$CC" -O3 -march=native -ffp-contract=off -fPIC -shared -o "$ENGINE" "$here/program/engine.c" "$here/program/inverse.c" -lm
fi
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
"${PYTHON:-python3}" -B "$here/program/make_texts.py" "$@"
