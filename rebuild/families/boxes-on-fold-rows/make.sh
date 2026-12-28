#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean (Python 3, zstd). Texts of other modules that it reads are looked for in OUT and in data/given.
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
cd "$(dirname "$0")" && exec python3 -B program/make.py "$1" "$2"
