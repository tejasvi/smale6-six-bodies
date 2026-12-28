#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE into the folder OUT
# bash make.sh --all OUT    writes all files
set -eu
python3 -I -B "$(dirname "$0")/program/cells.py" "$1" "$2"
