#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/leaf.py" "$1" "$2"
