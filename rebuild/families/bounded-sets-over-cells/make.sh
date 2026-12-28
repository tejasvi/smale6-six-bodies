#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE below OUT
# bash make.sh ALL OUT [LANES]     writes all texts of the family
# bash make.sh COVER CELL          searches the cover of a cell again and compares it with the table
set -eu
[ $# -ge 2 ] || { sed -n 2,4p "$0"; exit 1; }
if [ "$1" = COVER ]; then set -- COVER "$2"; else mkdir -p "$2"; out=$(cd "$2" && pwd); m=$1; shift 2; set -- "$m" "$out" "$@"; fi
cd "$(dirname "$0")"
exec "${PYTHON:-python3}" -B program/write_cell.py "$@"
