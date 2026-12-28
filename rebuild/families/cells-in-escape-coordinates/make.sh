#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean. MODULE may also be @FILE (a file with many names) or ALL (all 8,761). JOBS=n: n processes at once.
# Needs bash, zstd, a C compiler, Python 3 with numpy (no particular version). 5 to 10 seconds for one file on one processor. It reads only this folder; its work files stay in OUT/_work.
# Several calls may run side by side into one OUT: each has work files with its own number, and the two compiled parts are renamed into their place in one step.
set -u; M=${1:?MODULE}; O=${2:?OUT}; H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); P=$H/program; PY="${PYTHON:-python3} -B"; mkdir -p "$O/_work"; O=$(cd "$O" && pwd); W=$O/_work; n=$$
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
part() { local s=$1 b=$2; shift 2; [ -s "$b" ] || { ${CC:-cc} "$@" -shared -fPIC -o "$b.$n" "$P/$s" -lm && mv "$b.$n" "$b"; }; }
[ -s "${PK2K3_LIB:-}" ] || { export PK2K3_LIB=$W/pk2k_v3.so; part pk2k_v3.c "$PK2K3_LIB" -O2 || exit 1; }          # or name a library that is compiled already
[ -s "${NUMBERS_LIB:-}" ] || { export NUMBERS_LIB=$W/numbers.so; part numbers.c "$NUMBERS_LIB" -O3 -ffp-contract=off -march=native 2> "$W/cc.$n.txt" || part numbers.c "$NUMBERS_LIB" -O3 -ffp-contract=off || exit 1; }
$PY "$P/rows_of_modules.py" "$M" "$H/data" "$W/rows.$n.tsv" > "$W/kinds.$n.txt" || exit 1
$PY "$P/leaf.py" "$W/rows.$n.tsv" "$O" "$W/left.$n.tsv" || exit 2
[ ! -s "$W/left.$n.tsv" ] || { echo "$(wc -l < "$W/left.$n.tsv") files without the right sum ($(head -n 1 "$W/left.$n.tsv" | cut -f1) ..), not written. SAME_BYTES=0 writes them all the same."; exit 3; }
