#!/bin/bash
# make.sh MODULE OUT: writes OUT/TY3CSB2/<record>V1.lean; MODULE = ALL writes the whole family
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu; cd "$(dirname "$0")"; exec python3 -I program/print_cover.py "$1" "$2"
