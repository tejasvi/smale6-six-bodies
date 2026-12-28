#!/bin/bash
# bash make.sh MODULE OUT              writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh @LIST OUT [PROCESSES]   every module of the file LIST, one name a line;   bash make.sh all OUT [PROCESSES]   all of them
# with - for OUT it writes nothing and prints module and SHA-256 of each text.  Needs python3, zstd and a C++ compiler
set -eu
h=$(cd "$(dirname "$0")" && pwd)
case "$1" in @*) l=@$(readlink -f "${1#@}") ;; *) l=$1 ;; esac
case "$2" in -) o=- ;; *) mkdir -p "$2"; o=$(readlink -f "$2") ;; esac
exec python3 -I -B "$h/program/write_cells.py" "$h/data" "$o" "$l" ${3:-}
