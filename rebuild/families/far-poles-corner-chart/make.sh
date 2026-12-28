#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE at OUT/<path>.lean . Needs python3 (3.9 or later) with mpmath.
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu
cd "$(dirname "${BASH_SOURCE[0]}")"
exec "${PYTHON:-python3}" -B program/write_one.py "$1" "$2"
