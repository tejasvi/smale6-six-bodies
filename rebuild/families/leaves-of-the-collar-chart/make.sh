#!/bin/bash
# bash make.sh MODULE OUT        writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh @LIST OUT [LANES] every module of the file LIST (one name a line);   bash make.sh all OUT [LANES]   all of them
# needs python3 (3.8 or newer, nothing beside its own library), zstd and a C compiler; program/leaf.so is made at the first call
set -eu
case "$1" in @*) list=@$(readlink -f "${1#@}") ;; *) list=$1 ;; esac
mkdir -p "$2"
out=$(readlink -f "$2")
cd "$(dirname "$(readlink -f "$0")")"
library=program/leaf.so
[ -e "$library" ] || [ -w program ] || library=$out/.leaf.so
[ -e "$library" ] || { "${CC:-cc}" -O2 -ffp-contract=off -shared -fPIC -o "$library.$$" program/leaf.c program/linear.c program/power.c -lm; mv -f "$library.$$" "$library"; }
exec python3 -I -B program/print_texts.py data "$library" "$out" "$list" ${3:-}
