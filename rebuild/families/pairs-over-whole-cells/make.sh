#!/bin/bash
# bash make.sh MODULE OUT              writes the Lean text of MODULE to OUT/<path of the module>.lean
# bash make.sh --all BLOCK OUT [N]     writes all texts of one table data/<BLOCK>.zst with N processes
# bash make.sh --sums BLOCK [N]        prints MODULE TAB SHA-256 of its text for all of them, writes no file
# bash make.sh --blocks                prints the names of the tables
# Needs python3 (3.9 or later, nothing else), zstd, and a C++ compiler (CXX, else g++) or PAIR_SERIES = a finished program/series.cpp.
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu
cd "$(dirname "$0")"
if [ "${1:-}" = --blocks ]; then ls data | sed -n 's/\.zst$//p'; exit 0; fi
exec python3 -B program/make_module.py "$@"
