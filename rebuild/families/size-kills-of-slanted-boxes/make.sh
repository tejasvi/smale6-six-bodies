#!/bin/bash
# make.sh MODULE OUT: writes the text of MODULE (and its partner) to OUT/<its path>.lean
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
cd "$(dirname "${BASH_SOURCE[0]}")" && exec python3 -B program/write.py "$1" "$2"
