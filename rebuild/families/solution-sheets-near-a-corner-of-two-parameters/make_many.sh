#!/bin/bash
# make_many.sh NAMES OUT [LANES]      writes the Lean texts of all modules that the file NAMES names (one a line) to OUT/<their paths>.lean; the same as make.sh --all NAMES OUT LANES
set -eu
[ -r "$1" ] || { echo "no such file: $1" >&2; exit 1; }
[ -s "$1" ] || exit 0
exec bash "$(dirname "$0")/make.sh" --all "$1" "$2" "${3:-$(nproc)}"
