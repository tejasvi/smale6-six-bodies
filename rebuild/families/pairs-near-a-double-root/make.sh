#!/bin/bash
# make.sh MODULE OUT: writes all Lean files of the pair of roots that MODULE belongs to; PROCESSES=n: that many searches at a time (default 4)
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu; cd "$(dirname "$0")"; exec python3 -I program/pairs.py "$1" "$2" "${PROCESSES:-4}"
