#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean (Python 3, zstd). FPK.E.* reads texts of other modules, looked for in OUT and in data/given.
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
cd "$(dirname "$0")" && exec python3 -B program/make.py "$1" "$2"
