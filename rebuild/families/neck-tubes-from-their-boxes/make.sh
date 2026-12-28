#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean, and that of its partner (the same name with or without the ending Facts) beside it.
# Needs a C compiler and python3 with numpy 2.5.3 and sympy (PYTHON names another interpreter); python-flint makes it faster. An AMD processor with AVX-512 gives the published bytes of every file, see README.md.
set -eu; H=$(cd "$(dirname "$0")" && pwd); M=${1%Facts}; mkdir -p "$2"; O=$(cd "$2" && pwd); T=$(mktemp -d); trap 'find "$T" -delete' EXIT
f=$(awk -F'\t' -v m="$M" '$1 == m {print $7; exit}' "$H/data/files.tsv"); [ -n "$f" ] || { echo "not a module of this folder: $1" >&2; exit 3; }
. "$H/settings.sh"; form "$f"; LD_PRELOAD="$SAME" "${PYTHON:-python3}" "$H/program/write_tubes.py" "$O" "$M"
