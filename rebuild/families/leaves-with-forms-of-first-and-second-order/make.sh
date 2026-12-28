#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/<its path>.lean and compares its SHA-256
# bash make.sh @LIST OUT [LANES]   every module of the file LIST (one name a line)
# bash make.sh all OUT [LANES]     all 62,634 files
# bash make.sh check OUT [LANES]   makes all of them, writes only OUT/made_sums.tsv, compares every sum (check@LIST: only those of LIST)
# needs python3 (3.8 or newer) with mpmath 1.3, g++ and the GMP library with its header (packages python3-mpmath, libgmp-dev); PYTHON=<another python>; the compiled program goes to OUT/.roots
set -eu
case "$1" in @*) what=@$(readlink -f "${1#@}") ;; check@*) what=check@$(readlink -f "${1#check@}") ;; *) what=$1 ;; esac
mkdir -p "$2"
out=$(readlink -f "$2")
cd "$(dirname "$(readlink -f "$0")")"
if [ -z "${ROOTS:-}" ]; then
  export ROOTS=$out/.roots
  [ -x "$ROOTS" ] || { g++ -O2 -ffp-contract=off -o "$ROOTS.$$" program/roots.cpp -lgmp; mv "$ROOTS.$$" "$ROOTS"; }
fi
exec "${PYTHON:-python3}" -B program/write_texts.py data "$out" "$what" "${3:-1}"
