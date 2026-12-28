#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean. Needs a C compiler (gcc or clang) and python3 with numpy; every processor gives the published bytes.
# KIT_LIB=<folder> with the four compiled files (linear.so, product.so, equations.so, pk2k_v3.so) saves the compiling; without it they are compiled into a folder that goes away again.
set -eu; H=$(cd "$(dirname "$0")" && pwd); M=$1; mkdir -p "$2"; O=$(cd "$2" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; K=$H/program/kit
if [ -z "${KIT_LIB:-}" ]; then KIT_LIB=$T; for c in linear product equations pk2k_v3; do
  "${CC:-gcc}" -O3 -march=native -ffp-contract=off -shared -fPIC -o "$T/$c.so" "$K/$c.c" -lm 2> /dev/null || "${CC:-gcc}" -O3 -ffp-contract=off -shared -fPIC -o "$T/$c.so" "$K/$c.c" -lm; done; fi
B=${M#PCCNFB.F2L.}; [ "$B" != "$M" ] || { B=${M#PCCNFBL.}; B=${B%L}; }
[ -n "$(awk -F'\t' -v b="$B" '$1 == b {print $2; exit}' "$H/data/forms.tsv")" ] || { echo "no form for $M in data/forms.tsv: it goes out as a text" >&2; exit 3; }
export KIT_LIB PK2K="$KIT_LIB/pk2k_v3.so" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
"${PYTHON:-python3}" "$H/program/write_box_files.py" "$O" "$M"
