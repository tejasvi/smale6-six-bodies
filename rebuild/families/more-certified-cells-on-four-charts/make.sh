#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean ; needs python3 with numpy (any version, any processor)
# many files at once:  python3 program/cells.py -l NAMES OUT PROCESSES
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu
cd "$(dirname "$0")"
exec python3 -B program/cells.py "$1" "$2"
