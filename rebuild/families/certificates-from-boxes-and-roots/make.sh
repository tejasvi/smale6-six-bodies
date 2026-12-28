#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE (PKU5.C..) to OUT/PKU5/<name>.lean, together with all other files of its cell (the certificates of a whole cell are computed at once). A file that stands there already is left as it is; of several calls for one cell at the same time the first one works and the others wait for its files.
# LANES=8 processes; PYTHON=python3 with numpy and python-flint; CC=gcc.
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu; M=$1 O=$(mkdir -p "$2" && cd "$2" && pwd); H=$(cd "$(dirname "$0")" && pwd); N=${LANES:-8}; PY=${PYTHON:-python3}; A=$O/PKU5/${M#PKU5.}.lean; [ ! -s "$A" ] || exit 0
L=$(awk -F'\t' -v m="${M#PKU5.}" '!/^#/ && index(m, "C" $1) == 1 && length($1) > n {x = $0; r = substr(m, length($1) + 2); if (r ~ /^(P[0-9]+|Rec[0-9]*|[KULT])/) {n = length($1); y = x}} END {print y}' "$H/data/cells.tsv"); [ -n "$L" ] || { echo "no cell for $M"; exit 1; }
IFS=$'\t' read -r C PACK K R REC FORM X <<< "$L"
T=$(mktemp -d); D=$T; trap 'rm -rf "$T" "$D"; rm -f "$O/.C$C.lock"' EXIT; if command -v flock > /dev/null; then exec 9> "$O/.C$C.lock"; flock 9; [ ! -s "$A" ] || exit 0; fi
export LAST_DIGITS="$FORM" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1; X86=; [ "$(uname -m)" != x86_64 ] || X86=-march=x86-64-v3
cp -r "$H/program" "$T/program"; mkdir -p "$T/w/src" "$T/data/fit"; ln -s "$H/data/charts" "$H/data/charts-second-route" "$T/data/"; for f in fit-1 fit-2; do zstd -dcq "$H/data/fit/$f.zst" > "$T/data/fit/$f"; done; Z=$T/program/pk2kit/pk2k
${CC:-gcc} -O2 -fPIC -shared -o "$Z/pk2k_v3.so" "$Z/pk2k_v3.c" -lm; ${CC:-gcc} -O3 $X86 -ffp-contract=off -fPIC -shared -o "$Z/digits.so" "$Z/digits.c" -lm
P=$T/program/py; zstd -dcq "$H/data/cells/$C.json.zst" > "$T/w/search.json"; $PY -B "$P/c5_leaf_v3.py" "$T/w/search.json" "$T/w/src" "$N"
[ "$PACK" = - ] || $PY -B "$P/c5p5_pack_$PACK.py" "$T/w" "$C" "$K" $([ "$R" = - ] || echo "$R"); [ "$REC" = - ] || $PY -B "$P/c5p5_recsplit_v1.py" "$T/w" "$C" "$REC"
mkdir -p "$O/PKU5"; D=$(mktemp -d "$O/PKU5/.part.XXXXXX"); mv "$T"/w/src/PKU5/*.lean "$D/"; mv -f "$D"/*.lean "$O/PKU5/"; rmdir "$D"; [ -s "$A" ] || { echo "the cell has no file $M"; exit 1; }      # beside the place first, then each file in one step
