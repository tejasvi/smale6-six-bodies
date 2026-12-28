#!/bin/bash
# bash make.sh MODULE OUT        writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh @LIST OUT [LANES] every module of the file LIST (one name a line);   bash make.sh all OUT [LANES]   all of them
# needs python3 (3.8 or newer, nothing beside its own library) and a C compiler (gcc or clang; CC names another one); the C program is compiled once into OUT/.program
set -eu
case "$1" in @*) list=@$(readlink -f "${1#@}") ;; *) list=$1 ;; esac
mkdir -p "$2/.program"
out=$(readlink -f "$2")
cd "$(dirname "$(readlink -f "$0")")"
if [ ! -x "$out/.program/numbers" ]; then
  "${CC:-gcc}" -O2 -ffp-contract=off -w -o "$out/.program/numbers.$$" program/numbers.c program/glibc_steps.c -lm
  mv -f "$out/.program/numbers.$$" "$out/.program/numbers"
fi
exec python3 -I -B program/write_text.py data "$out/.program/numbers" "$out" "$list" ${3:-}
