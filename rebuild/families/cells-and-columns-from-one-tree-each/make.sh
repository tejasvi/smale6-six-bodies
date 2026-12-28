#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/MODULE.lean and compares its SHA-256 with data/new_sums.tsv.xz
# bash make.sh @LIST OUT [LANES]   every module of the file LIST (one name a line)
# bash make.sh all OUT [LANES]     all texts
# bash make.sh check OUT [LANES]   makes all of them, writes only OUT/made_sums.tsv, compares every sum (check@LIST: only those of LIST)
# needs python3 (3.8 or newer), its standard library only
set -eu
case "$1" in @*) what=@$(readlink -f "${1#@}") ;; check@*) what=check@$(readlink -f "${1#check@}") ;; *) what=$1 ;; esac
mkdir -p "$2"
out=$(readlink -f "$2")
cd "$(dirname "$(readlink -f "$0")")"
exec python3 -I -B program/write_texts.py data "$out" "$what" "${3:-1}"
