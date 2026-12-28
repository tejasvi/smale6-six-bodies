#!/bin/bash
# bash make.sh MODULE OUT      (bash make.sh all OUT LANES writes all texts)
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu; cd "$(dirname "$0")"; exec python3 -I -B program/write.py "$@"
