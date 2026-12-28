#!/bin/bash
# bash make.sh MODULE OUT              writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh @NAMES OUT [LANES]      the same for all names in the file NAMES (one a line), LANES processes side by side
# bash make.sh ALL OUT [LANES]         all 6,331
# bash make.sh MODULE -                writes nothing, lists the texts of other folders that MODULE is made from (also with @NAMES, ALL)
# Prints  module TAB SHA-256.  The F files need texts of two other folders below OUT (README.md, "What must be there first").  Needs bash and Python 3, no package.
set -eu
[ $# -ge 2 ] || { sed -n 2,6p "$0"; exit 2; }
case "$2" in -) o=-;; *) mkdir -p "$2"; o=$(readlink -f "$2");; esac
case "$1" in @*) n=@$(readlink -f "${1#@}");; *) n=$1;; esac
exec "${PYTHON:-python3}" -I -B "$(dirname "$(readlink -f "$0")")/program/texts.py" "$n" "$o" "${3:-1}"
