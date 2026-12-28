#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/<its path>.lean and compares its SHA-256
# bash make.sh @LIST OUT [LANES]   every module of the file LIST (one name a line)
# bash make.sh all OUT [LANES]     all 5,391 files (38 GB)
# bash make.sh check OUT [LANES]   makes all of them, writes only OUT/made_sums.tsv, compares every sum (check@LIST: only those of LIST)
# needs python3 (3.8 or newer, nothing beside its own library) and g++; the small C++ program is compiled at the first call into OUT/.records
set -eu
case "$1" in @*) what=@$(readlink -f "${1#@}") ;; check@*) what=check@$(readlink -f "${1#check@}") ;; *) what=$1 ;; esac
mkdir -p "$2"
out=$(readlink -f "$2")
cd "$(dirname "$(readlink -f "$0")")"
if [ -z "${RECORDS:-}" ]; then
  export RECORDS=$out/.records
  [ -x "$RECORDS" ] || { g++ -O2 -std=c++17 -ffp-contract=off -o "$RECORDS.$$" program/records.cpp; mv "$RECORDS.$$" "$RECORDS"; }
fi
exec python3 -B program/make_texts.py data "$out" "$what" "${3:-1}"
