#!/bin/bash
# bash make.sh MODULE OUT: the Lean text of MODULE below OUT.   bash make.sh @LIST OUT LANES: of every module of a list (one name a line).   bash make.sh all OUT LANES: all 40,585.
# bash make.sh names: the names of all modules.   bash make.sh needs MODULE: the certificate modules (package GCPL) whose texts have to stand below OUT first.
# Needs python3 (3.11 or later) without any further package; the variable PYTHON may name another python.
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
M=${1:-}; case "$M" in @*) M=@$(realpath "${M#@}");; names) cd "$(dirname "$0")" && exec "${PYTHON:-python3}" -B program/make.py names;; needs) cd "$(dirname "$0")" && exec "${PYTHON:-python3}" -B program/make.py needs "$2";; esac
O=$(realpath -m "$2") && cd "$(dirname "$0")" && exec "${PYTHON:-python3}" -B program/make.py "$M" "$O" ${3:-}
