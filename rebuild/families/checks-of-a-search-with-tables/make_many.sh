#!/bin/bash
# make_many.sh NAMES OUT [PROCESSES]: the same for every module named in NAMES (one a line)
# data/cells.tar is a plain tar with one pack for each class, c0.tar.zst, c1.tar.zst, ..: the texts of the class and their tables. data/files.tsv: module, pack, number of tables, bytes of the tables.
set -eu -o pipefail
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; export H O=$(cd "$2" && pwd); N=${3:-4}
export W=$(mktemp -d "$O/.work.XXXXXX"); trap 'find "$W" -type f -delete; find "$W" -depth -type d -empty -delete' EXIT
sort -u "$1" | awk 'NF' > "$W/names"
awk -F'\t' -v W="$W" 'NR==FNR {w[$1]=1; n++; next} ($1 in w) {print $1 > (W "/" $2 ".names"); m++; if (!($2 in p)) {p[$2]=1; print $2 > (W "/packs")}} END {if (m!=n) {print n-m " names are not in this folder" > "/dev/stderr"; exit 1}}' "$W/names" "$H/data/files.tsv"
one() {
  set -eu -o pipefail; k=$1; T="L6CheckF/C${k#c}"; B="data/f34k/$k"; mkdir -p "$W/$k" "$O/$T" "$O/$B"
  tar -x -O -f "$H/data/cells.tar" "$k.tar.zst" | zstd -dcq --long=27 | tar -x -f - -C "$W/$k"
  awk -F. '{print $3 ".lean"}' "$W/$k.names" > "$W/$k.texts"
  cd "$W/$k/$T"; xargs -d '\n' awk -F'"' '/^load_ctree /{sub(/^.*\//, "", $2); print $2}' < "$W/$k.texts" > "$W/$k.tables"      # the tables that these texts name
  cd "$W/$k/$B"; xargs -d '\n' mv -f -t "$O/$B" < "$W/$k.tables"      # renamed into place, the tables before the texts: whoever looks meets a whole file or none
  cd "$W/$k/$T"; xargs -d '\n' mv -f -t "$O/$T" < "$W/$k.texts"
}; export -f one
xargs -P "$N" -I{} bash -c 'one "$1"' _ {} < "$W/packs"
