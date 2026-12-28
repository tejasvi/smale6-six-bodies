#!/bin/bash
# bash make_many.sh NAMES OUT   NAMES = a file with one module name a line: writes all files of every cell that is named, each cell once, into the folder OUT
# JOBS=N                        N of them side by side (else as many as there are processors); KERNELS=FOLDER as in make.sh
set -eu
names=$(readlink -m "$1"); [ -r "$names" ] || { echo "no such file: $1" >&2; exit 1; }
mkdir -p "$2"; out=$(cd "$2" && pwd); here=$(cd "$(dirname "$0")" && pwd)
if [ -z "${KERNELS:-}" ]; then
  KERNELS=$(mktemp -d)
  trap 'rm -r "$KERNELS"' EXIT
  for k in tm4k_v2 cb_tm2k_v1 small_steps; do cc -O3 -march=x86-64-v3 -ffp-contract=off -shared -fPIC -o "$KERNELS/$k.so" "$here/program/$k.c" -lm; done
fi
export KERNELS
sed 's/[.][^.]*$//' "$names" | sort -u | xargs -r -P "${JOBS:-$(env -u OMP_NUM_THREADS nproc)}" -I{} python3 -I -B "$here/program/make_cell.py" {} "$out"
