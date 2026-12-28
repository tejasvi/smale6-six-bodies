#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE, and the other texts of the same cell, below OUT. Needs python3 with numpy in the PATH.
# make.sh --all OUT [PROCESSES]: writes all texts of this folder, one cell after the other; a cell whose Piece.lean stands there is not done again.
# The last digits do not depend on the processor (README.md, same bytes on every processor).
# A C compiler makes the three small programs; without one the same numbers come out of python, some eighty times slower. With KERNEL_DIR in the environment ready-made ones are taken:
#   mkdir k; for f in tm4k_v2 cb_tm2k_v1 small_steps; do cc -O3 -ffp-contract=off -shared -fPIC -o k/$f.so program/$f.c -lm; done; export KERNEL_DIR=$PWD/k
set -eu
D=$(cd "$(dirname "$0")" && pwd)
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
if [ -z "${KERNEL_DIR:-}" ]; then
  CC=${CC:-$(command -v cc || command -v gcc || command -v clang || true)}
  if [ -n "$CC" ]; then
    KERNEL_DIR=$(mktemp -d); export KERNEL_DIR; trap 'rm -r "$KERNEL_DIR"' EXIT
    for f in tm4k_v2 cb_tm2k_v1 small_steps; do "$CC" -O3 -ffp-contract=off -shared -fPIC -o "$KERNEL_DIR/$f.so" "$D/program/$f.c" -lm; done
  else export KT4RUN=0 CB_TM2K=0; fi
fi
if [ "$1" = --all ]; then
  export D OUT=$2
  grep -v '^#' "$D/data/cells.tsv" | cut -f1 | xargs -P "${3:-1}" -I{} bash -c 'm={}; [ -s "$OUT/${m//.//}/Piece.lean" ] || python3 "$D/program/cell.py" "$m.Piece" "$OUT"'
else
  python3 "$D/program/cell.py" "$1" "$2"
fi
