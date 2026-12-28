#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh --cell CELL OUT     all files of one cell, for instance  --cell 54_55_17
# bash make.sh --list              the names of all files of this folder
set -eu
exec python3 -I -B "$(dirname "$0")/program/make.py" "$@"
