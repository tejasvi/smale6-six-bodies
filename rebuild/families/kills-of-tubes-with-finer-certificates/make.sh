#!/bin/bash
# bash make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu
out=$(mkdir -p "$2" && cd "$2" && pwd)
cd "$(dirname "$0")"
exec "${PYTHON:-python3}" -B program/write_text.py "$1" "$out"
