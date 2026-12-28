#!/bin/bash
# make.sh MODULE OUT: writes all Lean files of the record that MODULE belongs to
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu; cd "$(dirname "$0")"; exec python3 -I program/window_kills.py "$1" "$2"
