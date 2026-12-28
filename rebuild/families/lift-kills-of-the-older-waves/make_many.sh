#!/bin/bash
# bash make_many.sh NAMES OUT [PROCESSES]      the same for a file with one module name a line, block by block, all processors at once
set -eu -o pipefail
n=$(readlink -f "$1"); mkdir -p "$2"; out=$(cd "$2" && pwd); cd "$(dirname "$0")"; export n out bin=${EXPAND_BIN:-$out/.expand}
need=$(awk -F'\t' 'NR == FNR {if ($1 != "") w[$1] = 1; next} ($1 in w) {n++; if (!($2 in b)) {b[$2] = 1; print $2}} END {for (x in w) m++; if (n != m) {print m - n " names are not in this folder" > "/dev/stderr"; exit 2}}' "$n" <(xz -dc data/index.tsv.xz))
[ -x "$bin" ] || { g++ -O3 -march=native -ffp-contract=off -std=c++17 -o "$bin.$$" program/expand.cpp -lquadmath; mv "$bin.$$" "$bin"; }
block() {     # prints the place of block $1; if it is not unpacked yet, this one member is taken out of its tar file
  local d t p; for d in data "$out/.blocks"; do [ -s "$d/$1.xz" ] && { echo "$d/$1.xz"; return 0; }; done
  d=data; [ -w data ] || { d=$out/.blocks; mkdir -p "$d"; }; p=$d/.$1.$BASHPID
  for t in blocks_*.tar; do tar -tf "$t" "data/$1.xz" > /dev/null 2>&1 || continue; tar -xOf "$t" "data/$1.xz" > "$p" && mv "$p" "$d/$1.xz" && { echo "$d/$1.xz"; return 0; }; done
  echo "the block $1 is not here: the tar files of DATA.tsv belong into this folder" >&2; return 1; }
one() {      # the texts of one block, each held against its SHA-256
  set -eu -o pipefail; local w b; b=$(block "$1"); w=$(awk -F'\t' -v b="$1" 'NR == FNR {w[$1] = 1; next} $2 == b && ($1 in w)' "$n" <(xz -dc data/index.tsv.xz))
  "$bin" -write program/equations.txt <(xz -dc "$b") <(printf '%s\n' "$w") "$out"
  awk -F'\t' -v o="$out" '{p = $1; gsub(/\./, "/", p); print $3 "  " o "/" p ".lean"}' <<< "$w" | sha256sum -c --quiet
}
export -f block one; printf '%s\n' $need | xargs -r -P "${3:-$(nproc)}" -I{} bash -c 'one {}'
