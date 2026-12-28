#!/bin/bash
# make_many.sh NAMES OUT [LANES]      writes the Lean texts of all modules that the file NAMES names (one a line) to OUT/<their paths>.lean; every pack is opened once
# The same texts as make.sh MODULE OUT for each of them, only much faster. Ends with 1 when a name is not there or a text has another sum than data/SUMS.tsv.zst.
set -eu
H=$(cd "$(dirname "$0")" && pwd)
[ -r "$1" ] || { echo "no such file: $1" >&2; exit 1; }
[ -s "$1" ] || exit 0
bash "$H/make.sh" "$(sed -n '1{s/[[:space:]].*//;p}' "$1")" "$2"          # one text first: it compiles the program
exec python3 -B "$H/make_many.py" "${CELLS_BUILD:-$H/build}/cells" "$1" "$2" "${3:-$(nproc)}"
