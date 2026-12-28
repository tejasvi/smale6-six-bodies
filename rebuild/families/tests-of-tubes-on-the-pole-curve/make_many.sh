#!/bin/bash
# bash make_many.sh NAMES OUT [PROCESSES]      the same for a file with one module name a line, all processors at once
set -eu -o pipefail
n=$(readlink -f "$1"); mkdir -p "$2"; out=$(cd "$2" && pwd); cd "$(dirname "$0")"; export n out bin=${PARTS_BIN:-$out/.parts}
[ -x "$bin" ] || { g++ -O3 -march=native -ffp-contract=off -std=c++17 -o "$bin.$$" program/parts.cpp -lquadmath; mv "$bin.$$" "$bin"; }
sed 's/\.[^.]*$//' "$n" | sort | uniq -c | while read -r k g; do [ -s "data/$g.xz" ] || { echo "no table for $g" >&2; exit 2; }; p=$(( (k + 199) / 200 )); for ((i = 0; i < p; i++)); do echo "$g $i $p"; done; done |
  xargs -r -P "${3:-$(nproc)}" -L 1 bash -c '"$bin" -write program/kit.txt <(xz -dc "data/$0.xz") "$n" "$out" "$1" "$2"'
