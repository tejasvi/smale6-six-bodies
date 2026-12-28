#!/bin/bash
# make_many.sh NAMES OUT [PROCESSES]: writes the Lean texts of all modules named in the file NAMES (one a line) below OUT. Every cell is computed once, PROCESSES of them side by side (default 1);
# a cell whose named texts all lie below OUT is not done again, so a run that was cut goes on where it stopped. The three small programs are compiled once if there is a C compiler (see make.sh).
set -eu
D=$(cd "$(dirname "$0")" && pwd); OUT=$2
if [ -z "${KERNEL_DIR:-}" ]; then
  CC=${CC:-$(command -v cc || command -v gcc || command -v clang || true)}
  if [ -n "$CC" ]; then
    KERNEL_DIR=$(mktemp -d); export KERNEL_DIR; trap 'rm -r "$KERNEL_DIR"' EXIT
    for f in tm4k_v2 cb_tm2k_v1 small_steps; do "$CC" -O3 -ffp-contract=off -shared -fPIC -o "$KERNEL_DIR/$f.so" "$D/program/$f.c" -lm; done
  fi
fi
while IFS= read -r m; do [ -z "$m" ] || [ -s "$OUT/${m//.//}.lean" ] || printf '%s\n' "${m%.*}"; done < "$1" | sort -u | xargs -r -P "${3:-1}" -I{} bash "$D/make.sh" {}.Piece "$OUT"
bad=0; while IFS= read -r m; do [ -z "$m" ] || [ -s "$OUT/${m//.//}.lean" ] || { echo "not written: $m" >&2; bad=1; }; done < "$1"; exit $bad
