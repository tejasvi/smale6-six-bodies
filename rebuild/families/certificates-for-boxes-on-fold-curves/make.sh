#!/bin/bash
# make.sh MODULE OUT      the Lean text of MODULE at OUT/<its path>.lean
# make.sh all OUT [N]     every text of the table, N groups at a time
# Needs a C++17 compiler with 128-bit integers (g++, or CXX=clang++) and zstd; reads only this folder.
# Every text is compared with its SHA-256 in data/index.tsv: another sum = one sentence and code 3.
# The compiled program is kept in work/, or in OUT/.work when this folder can not be written.
set -euo pipefail; export LC_ALL=C
[ $# -ge 2 ] || { echo "make.sh MODULE OUT   or   make.sh all OUT [N]"; exit 2; }
M=$1; N=${3:-4}; mkdir -p "$2"; O=$(cd "$2" && pwd); cd "$(dirname "$0")"
W=$PWD/work; { mkdir -p "$W" 2>/dev/null && [ -w "$W" ]; } || { W=$O/.work; mkdir -p "$W"; }
[ -x "$W/folds" ] || { ${CXX:-g++} -std=c++17 -O2 -ffp-contract=off -o "$W/folds.$$" program/folds.cpp && mv "$W/folds.$$" "$W/folds"; }
compare() { (cd "$O" && sha256sum -c --quiet --strict -) || { echo "make.sh: other digits than the published sums"; exit 3; }; }
if [ "$M" = all ]; then
  export W O; ls data/g*.zst | xargs -P "$N" -I{} bash -c 'set -o pipefail; zstd -dcq "$1" | "$W/folds" all "$O"' _ {}
  awk '{p = $1; gsub(/\./, "/", p); print $3 "  " p ".lean"}' data/index.tsv | compare
else
  read -r g s <<< "$(awk -v m="$M" '$1 == m {print $2, $3; exit}' data/index.tsv)" || true; [ -n "${g:-}" ] || { echo "make.sh: $M is not in data/index.tsv"; exit 1; }
  p=$(printf '%s' "$M" | tr . /).lean; mkdir -p "$O/$(dirname "$p")"; zstd -dcq "data/$g.zst" | "$W/folds" write "$M" > "$O/$p.part"; mv "$O/$p.part" "$O/$p"; echo "$s  $p" | compare
fi
