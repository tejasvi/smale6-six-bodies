#!/bin/bash
# bash make.sh MODULE OUT: the Lean text of MODULE, and of the whole leaf it belongs to, below OUT.   bash make.sh @LIST OUT LANES: of every module of a list (one name a line).
# Needs python3 (3.11 or later) without any further package; the variable PYTHON may name another python.
M=$1; case "$M" in @*) M=@$(realpath "${M#@}");; esac; O=$(realpath -m "$2") && cd "$(dirname "$0")" && exec "${PYTHON:-python3}" -B program/make.py "$M" "$O" ${3:-}
