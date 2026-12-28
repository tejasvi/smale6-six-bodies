#!/bin/bash
# bash make.sh MODULE OUT         writes the Lean text of MODULE to OUT/MODULE.lean
# bash make.sh @LIST OUT [LANES]  every module of the file LIST (one name a line);   bash make.sh all OUT [LANES]   all of them
# bash make.sh check OUT [LANES]  writes every text, keeps only its SHA-256 and compares it with data/new_sums.tsv.xz
# needs python3 (3.8 or newer) and nothing beside its own library
set -eu
case "$1" in @*) list=@$(readlink -f "${1#@}") ;; *) list=$1 ;; esac
mkdir -p "$2"
out=$(readlink -f "$2")
cd "$(dirname "$(readlink -f "$0")")"
exec python3 -I -B program/write_text.py data "$out" "$list" ${3:-}
