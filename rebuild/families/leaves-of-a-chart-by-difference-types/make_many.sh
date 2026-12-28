#!/bin/bash
# make_many.sh NAMES OUT [LANES]      writes the Lean texts of all modules that the file NAMES names (one a line) to OUT/<their paths>.lean, 200 in one call of make.sh, LANES calls at a time
# Ends with another code than 0 when a name is not there or a text has another sum than data/sums.tsv.xz.
set -eu
H=$(cd "$(dirname "$0")" && pwd)
N=$(realpath "$1"); OUT=$(realpath -m "$2"); export H OUT
[ -r "$N" ] || { echo "no such file: $1" >&2; exit 1; }
[ -s "$N" ] || exit 0
bash "$H/make.sh" "$(sort "$N" | sed -n 1p)" "$OUT"                       # one text first: it compiles the program
sort "$N" | tr '\n' '\0' | xargs -0 -n 200 -P "${3:-$(nproc)}" bash -c 'bash "$H/make.sh" "$@" "$OUT"' make
