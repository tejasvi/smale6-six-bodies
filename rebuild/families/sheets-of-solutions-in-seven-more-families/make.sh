#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean ; needs python3 (3.8 or later), nothing else
# many files at once:  python3 -B program/texts.py -l NAMES OUT PROCESSES
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu
cd "$(dirname "$(readlink -f "$0")")"
exec python3 -B program/texts.py "$1" "$2"
