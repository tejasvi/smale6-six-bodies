#!/bin/bash
# bash make.sh NAME OUT           the file NAME (for example D3PTMN3BLnLeaf_S0S_r00c26_r3_R1_n12_v2_s), written into OUT
# bash make.sh @LIST OUT LANES    the names in the file LIST, LANES of them at a time
# bash make.sh all OUT LANES      all files
# Every text is held against its SHA-256. Exit 0: all have the published sum; 3: a text has other last digits on this machine; another number: no text.
# Needs a C compiler, Python 3 and numpy (CC=.. PYTHON=.. name others; ENGINE=.. an engine that is compiled already) and a processor with AVX2.
set -u
[ $# -ge 2 ] || { awk 'NR > 1 && /^#/ {print substr($0, 3)}' "$0"; exit 2; }
H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); W=$1; O=$2; mkdir -p "$O" || exit 1
if [ -z "${ENGINE:-}" ]; then
  C=${CC:-$(command -v cc || command -v gcc || command -v clang)}; [ -n "$C" ] || { echo "make.sh: no C compiler"; exit 1; }
  E="$O/.engine.$$.so"; trap 'rm -f "$E"' EXIT
  "$C" -O3 -march=x86-64-v3 -ffp-contract=off -fPIC -shared -o "$E" "$H/program/engine.c" "$H/program/inverse.c" -lm || { echo "make.sh: the engine does not compile"; exit 1; }
  E=$(cd "$O" && pwd)/${E##*/}; export ENGINE="$E"
fi
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
"${PYTHON:-python3}" "$H/program/make_texts.py" "$W" "$O" "${3:-1}"
