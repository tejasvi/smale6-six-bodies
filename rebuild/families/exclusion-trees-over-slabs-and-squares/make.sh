#!/bin/bash
# make.sh MODULE OUT: write the Lean text of one module S0EUM.s<slab>_<path> to OUT/S0EUM/s<slab>_<path>.lean
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
case "$1" in S0EUM.s[0-9][0-9]_*) ;; *) echo "make.sh: only modules S0EUM.s<slab>_<path>" >&2; exit 2;; esac
exec python3 -I -B "$here/program/write_cell.py" "$here/data" "${1#S0EUM.}" "$2"
