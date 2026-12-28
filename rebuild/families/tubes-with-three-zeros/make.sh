#!/bin/bash
# bash make.sh MODULE OUT: writes the Lean text of MODULE (ZF9.<tube>.<file>) to OUT/<its path>.lean, one second for most files
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu; cd "$(dirname "$0")"
exec python3 -B program/write_tube.py data "$2" "$1"
