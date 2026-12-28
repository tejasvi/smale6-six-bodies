#!/bin/bash
# bash make.sh MODULE OUT        writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh @LIST OUT [LANES] every module of the file LIST (one name a line);   bash make.sh all OUT [LANES]   all of them
# bash make.sh all - [LANES]     writes nothing, only holds every text against its SHA-256
# needs python3 (3.8 or newer) and zstd; with the package python-flint the leaves take a fifth of the time
set -eu
case "$1" in @*) list=@$(readlink -f "${1#@}") ;; *) list=$1 ;; esac
out=-
if [ "$2" != - ]; then mkdir -p "$2"; out=$(readlink -f "$2"); fi
cd "$(dirname "$(readlink -f "$0")")"
exec python3 -I -B program/print_texts.py data "$out" "$list" ${3:-}
