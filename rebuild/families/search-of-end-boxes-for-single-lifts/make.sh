#!/bin/bash
# bash make.sh MODULE OUT     MODULE = CLU5S.E.<stem>.d<i>: the search for this datum, then its Lean text at OUT/<path>.lean; seconds to a few minutes
# bash make.sh --list         the names of all 21,516 modules
# Needs gcc and g++ with OpenMP, Python 3.8 or later, zstd; x86-64 with AVX2, for the files marked 4 in data/names.zst with AVX-512. The program is put together once, out of its assembly text and fixed_digits.c (search.cpp is there to be read), and kept in the folder for temporary files, never here.
set -euo pipefail; export LC_ALL=C; H=$(dirname "$(readlink -f "$0")"); O=; if [ $# -ge 2 ]; then mkdir -p "$2"; O=$(readlink -f "$2"); fi; cd "$H"
if [ "${1:-}" = --list ]; then zstd -dcq data/names.zst | cut -f1; exit 0; fi; [ $# -ge 2 ] || { grep '^# bash' "$0" >&2; exit 2; }
[[ $1 =~ ^CLU5S\.E\.(R([0-9]+)M[A-Za-z0-9]+)\.d([0-9]+)$ ]] || { echo "no such module: $1" >&2; exit 1; }; st=${BASH_REMATCH[1]} row=${BASH_REMATCH[2]} i=${BASH_REMATCH[3]}
v=${VARIANT:-$(zstd -dcq data/names.zst | awk -F'\t' -v m="$1" '$1 == m {x = $2} END {print x}')}; c=$(awk -v r="$row" '$1 == r {print $2}' data/classes.txt); [ -n "$v" ] && [ -n "$c" ] || { echo "no such module: $1" >&2; exit 1; }
low=0; if [ "$v" = 4 ] && ! { grep -q -w avx512f /proc/cpuinfo && grep -q -w avx512dq /proc/cpuinfo && grep -q -w avx512vl /proc/cpuinfo && grep -q -w avx512bw /proc/cpuinfo; }; then v=3; low=1; echo "no AVX-512 here: the search may take other boxes, and the text then has other bytes than ours (same theorem); end code 3" >&2; fi
B=${TMPDIR:-/tmp}/end_boxes_$(cat program/search/* | sha256sum | cut -c1-16)_v${v}_$(id -u)
if [ ! -x "$B" ]; then t=$(mktemp "$B.XXXXXX"); zstd -dcq program/search/search_v$v.s.zst > "$t.s"; gcc -O2 -march=x86-64-v3 -ffp-contract=off -c -o "$t.o" program/search/fixed_digits.c; g++ -fopenmp -o "$t" "$t.s" "$t.o" -lm; rm "$t.s" "$t.o"; chmod 755 "$t"; mv "$t" "$B"; fi
W=$(mktemp -d "${TMPDIR:-/tmp}/end_boxes.XXXXXX"); trap 'rm -r "$W"' EXIT; cd "$W"; mkdir tubes
export RCM=1.01 OMP_NUM_THREADS=1 MALLOC_ARENA_MAX=1 NDIR=384 PYTHONDONTWRITEBYTECODE=1; ulimit -s unlimited 2> /dev/null || ulimit -s 1000000 2> /dev/null || :
for z in "$H/data/tubes/$st.lean.zst" "$H/data/tubes/$st"x[0-9]*.lean.zst; do if [ -e "$z" ]; then f=${z##*/}; zstd -dcq "$z" > "tubes/${f%.zst}"; fi; done
python3 -I "$H/program/lines.py" tubes "$st" "$c" "$i" > in.txt; : > none.txt
"$B" "$H/data/charts.txt" none.txt rows.tsv cert=in.txt lean=1 uni=0 uk=0 tube=7 yown=1 sw=1 spv=0 rsv=.003 top=.97 dep=60 aff=3 verb=2 rsc=3 trs=1 rdep=20 pbud=60000 siz=1 hv=1 hvp=20 crat=.4 mgn=1.03 spv=1 gv=2 lvp=1 mrk=1 mir=1 sq=0 ocr=.3 > search.txt 2>&1
python3 -I "$H/program/text/write_text.py" in.txt rows.tsv src st.tsv jobs.tsv PK=CLU5S NS=E CMAX=4 NP=1 > text.txt 2>&1 || { tail -n 3 text.txt >&2; exit 5; }
f=${1//.//}.lean; [ -s "src/$f" ] || { echo "the search left a side open: $1" >&2; exit 4; }; mkdir -p "$O/$(dirname "$f")"; cp "src/$f" "$O/$f"; exit "$((3 * low))"
