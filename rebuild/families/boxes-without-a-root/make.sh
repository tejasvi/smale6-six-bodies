#!/bin/bash
# make.sh FIELD OUT : writes all Lean texts of one field (CSFRB.<field> and its parts) to OUT/<path>.lean ; needs python3, cc and zstd; reads only this folder
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu
cd "$(dirname "$0")"
exec python3 -B program/make.py "${1:?CSFRB.FIELD}" "${2:?OUT}"
