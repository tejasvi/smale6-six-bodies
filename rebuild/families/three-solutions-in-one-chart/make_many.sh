#!/bin/bash
# bash make_many.sh NAMES OUT [PROCESSES]      the same for a file with one module name a line, block by block, all processors at once
set -eu -o pipefail
n=$(readlink -f "$1"); mkdir -p "$2"; out=$(cd "$2" && pwd); cd "$(dirname "$0")"; export n out bin=${EXPAND_BIN:-$out/.expand}
need=$(awk -F'\t' 'NR == FNR {if ($1 != "") w[$1] = 1; next} ($1 in w) {n++; if (!($2 in b)) {b[$2] = 1; print $2}} END {for (x in w) m++; if (n != m) {print m - n " names are not in this folder" > "/dev/stderr"; exit 2}}' "$n" <(xz -dc data/index.tsv.xz))
for b in $need; do [ -s "data/$b.xz" ] || { echo "the block $b is missing" >&2; exit 3; }; done
[ -x "$bin" ] || { ${CXX:-g++} -O3 -march=native -ffp-contract=off -std=c++17 -o "$bin.$$" program/expand.cpp -lquadmath; mv "$bin.$$" "$bin"; }
one() {      # the texts of one block, each held against its SHA-256
  set -eu -o pipefail; local w; w=$(awk -F'\t' -v b="$1" 'NR == FNR {w[$1] = 1; next} $2 == b && ($1 in w)' "$n" <(xz -dc data/index.tsv.xz))
  "$bin" -write program/equations.txt <(xz -dc "data/$1.xz") <(printf '%s\n' "$w") "$out"
  awk -F'\t' -v o="$out" '{p = $1; gsub(/\./, "/", p); print $3 "  " o "/" p ".lean"}' <<< "$w" | sha256sum -c --quiet
}
export -f one; printf '%s\n' $need | xargs -r -P "${3:-$(nproc)}" -I{} bash -c 'one {}'
