#!/bin/bash
# bash make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean
set -eu
mkdir -p "$2"; o=$(readlink -f "$2")
cd "$(dirname "$0")"
exec "${PYTHON:-python3}" -B program/special_roots.py "$1" "$o"
