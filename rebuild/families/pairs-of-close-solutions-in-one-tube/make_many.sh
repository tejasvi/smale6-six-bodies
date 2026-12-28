#!/bin/bash
# make_many.sh NAMES OUT: NAMES = a file with one module name a line. Writes every block that holds one of them, each block once, as many side by side as there are processors (JOBS=n: n of them).
# A name that does not stand in the index: the others are written all the same, then one sentence and code 1.
set -eu -o pipefail
n=$(readlink -f "$1"); mkdir -p "$2"; out=$(readlink -f "$2"); cd "$(dirname "$(readlink -f "$0")")"; [ -s "$n" ] || exit 0
L=$(zstd -dcq data/index.tsv.zst | awk -F'\t' 'NR == FNR {if ($1 != "") w[$1]; next} $1 in w {b[$2]; delete w[$1]} END {for (k in b) print k; for (k in w) print "? " k}' "$n" - | sort)
B=$(sed -n '/^b/p' <<< "$L"); no=$(sed -n 's/^? //p' <<< "$L")
if [ -n "$B" ]; then
  bash make.sh "$(head -n 1 <<< "$B")" "$out"      # the first block alone: this call compiles the program
  tail -n +2 <<< "$B" | xargs -r -P "${JOBS:-$(nproc)}" -I{} bash make.sh {} "$out"
fi
[ -z "$no" ] || { echo "$(wc -l <<< "$no") names do not stand in data/index.tsv.zst, the first: $(head -n 1 <<< "$no")" >&2; exit 1; }
