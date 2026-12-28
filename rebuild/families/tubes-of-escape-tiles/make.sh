#!/bin/bash
# bash make.sh MODULE OUT        writes the Lean text of MODULE to OUT/MODULE.lean
# bash make.sh ALL OUT [LANES]   writes all texts
# bash make.sh TESTS OUT [LANES] writes the files of tests and of rows alone, without the data WUD and WXD
set -eu
[ $# -ge 2 ] || { sed -n 2,4p "$0"; exit 1; }
mkdir -p "$2"; out=$(cd "$2" && pwd); m=$1; shift 2
cd "$(dirname "$0")"
exec python3 -B program/write_tube.py "$m" "$out" "$@"
