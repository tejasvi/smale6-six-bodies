#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE below OUT, and with it the other file of the pair (a leaf NTW.x and NTW.xFacts belong together). MODULE may also be @FILE, a file with many names.
# Needs bash, zstd, a C compiler, Python 3 with numpy and sympy. 15 to 60 seconds for one leaf, less for each further leaf of the same cell; one processor. It reads only this folder; its work files lie in OUT/_work.* and go at the end. Any number of calls may run side by side into one OUT: a finished text comes into its place in one step.
set -u; M=${1:?MODULE}; O=${2:?OUT}; H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); P=$H/program; PY="${PYTHON:-python3} -B"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1; mkdir -p "$O"; O=$(cd "$O" && pwd); W=$(mktemp -d "$O/_work.XXXXXX") || exit 1; trap 'rm -r "$W"' EXIT
[ -s "${PK2K3_LIB:-}" ] || { export PK2K3_LIB=$W/pk2k_v3.so; ${CC:-cc} -O2 -shared -fPIC -o "$PK2K3_LIB" "$P/pk2k_v3.c" -lm || exit 1; }   # or name a library that is compiled already
# The certificates start in floating point. The matrix library inside of numpy chooses kernel and block sizes by the processor, and with them the last digits. The table names the choice under which a
# leaf was made (README.md); should the text not get the sum of the table, the other three are tried in turn. SAME_BYTES=0 leaves the choice to the machine: other last digits, the same statements.
arith() { unset NPY_DISABLE_CPU_FEATURES; case $1 in 1) export OPENBLAS_CORETYPE=SkylakeX OPENBLAS_L2_SIZE=1024;; 2) export OPENBLAS_CORETYPE=SkylakeX OPENBLAS_L2_SIZE=2048;; 3) export OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE=512;;
  4) export OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE=512 NPY_DISABLE_CPU_FEATURES="X86_V4 AVX512_ICL AVX512_SPR";; esac; }
K=$($PY "$P/rows_of_modules.py" "$M" "$H/data" "$W") || exit 1; r=0
for k in $K; do f=$W/rows.$k.tsv; for s in $k $(tr -d "$k " <<< '1 2 3 4' | sed 's/./& /g'); do
    [ "${SAME_BYTES:-1}" = 1 ] && arith $s; $PY "$P/leaf.py" "$f" "$H/data" "$W/out" "$W/left.$k.$s.tsv" 2> "$W/err.$k.$s.txt" || { tail -n 2 "$W/err.$k.$s.txt"; exit 2; }; f=$W/left.$k.$s.tsv; [ -s "$f" ] || break; done
  [ -s "$f" ] && { echo "$(wc -l < "$f") leaves without the right sum: this processor gives other last digits. SAME_BYTES=0 writes them all the same."; r=3; }; done
[ -d "$W/out" ] && for d in "$W"/out/*/; do n=$(basename "$d"); mkdir -p "$O/$n"; find "$d" -type f -exec mv -f -t "$O/$n" {} + || r=4; done; exit $r
