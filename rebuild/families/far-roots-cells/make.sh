#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE, and of the other files of the same cell, into the folder OUT
# KERNELS=FOLDER            a folder that already holds the two compiled kernels (else they are compiled for this call)
set -eu
here=$(cd "$(dirname "$0")" && pwd)
if [ -z "${KERNELS:-}" ]; then
  KERNELS=$(mktemp -d)
  trap 'rm -r "$KERNELS"' EXIT
  for k in tm4k_v2 cb_tm2k_v1 small_steps; do cc -O3 -march=x86-64-v3 -ffp-contract=off -shared -fPIC -o "$KERNELS/$k.so" "$here/program/$k.c" -lm; done
fi
export KERNELS
python3 -I -B "$here/program/make_cell.py" "$1" "$2"
