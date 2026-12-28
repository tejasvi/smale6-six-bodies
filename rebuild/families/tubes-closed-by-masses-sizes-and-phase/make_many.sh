#!/bin/bash
# bash make_many.sh NAMES OUT [PROCESSES]      the same for a file with one module name a line, all processors at once
set -eu -o pipefail
n=$(readlink -f "$1"); mkdir -p "$2"; out=$(cd "$2" && pwd); cd "$(dirname "$0")"; export n out bin=${PHASE_BIN:-$out/.phase}
[ -x "$bin" ] || { g++ -O3 -march=native -ffp-contract=off -std=c++17 -o "$bin.$$" program/phase.cpp -lquadmath; mv "$bin.$$" "$bin"; }
sed 's/[0-9]*$//' "$n" | sort | uniq -c | while read -r k g; do [ -s "data/$g.xz" ] || { echo "no table for $g" >&2; exit 2; }; p=$(( (k + 49) / 50 )); for ((i = 0; i < p; i++)); do echo "$g $i $p"; done; done |
  xargs -r -P "${3:-$(nproc)}" -L 1 bash -c 'set -o pipefail; "$bin" -write program/forms.txt <(xz -dc "data/$0.xz") "$n" "$out" "$1" "$2"'
