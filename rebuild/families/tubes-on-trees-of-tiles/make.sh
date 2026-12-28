#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean .  PYTHON names another python3; Python 3.14 or the program zstd has to be there.
set -eu
out=$(realpath -m "$2")
cd "$(dirname "$0")"
exec "${PYTHON:-python3}" -I -B program/deep_trees.py "$1" "$out"
