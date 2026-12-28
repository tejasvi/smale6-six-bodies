#!/bin/bash
# make.sh MODULE OUT    writes the Lean text of MODULE to OUT/<its path>.lean
exec python3 -I -B "$(dirname "$0")/program/box_files.py" "$1" "$2"
