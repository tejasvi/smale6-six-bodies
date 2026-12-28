#!/bin/bash
# bash make.sh MODULE OUT         writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh @LIST OUT [LANES]  every module of the file LIST (one name a line);   bash make.sh all OUT [LANES]   all of them
# needs python3 (another one: PYTHON=...) with its standard library, zstd, and a C compiler (cc, or CC=...); any processor
set -eu
case "$1" in @*) list=@$(readlink -f "${1#@}") ;; *) list=$1 ;; esac
mkdir -p "$2"
out=$(readlink -f "$2")
cd "$(dirname "$(readlink -f "$0")")"
exec "${PYTHON:-python3}" -B program/write_texts.py data "$out" "$list" ${3:-}
