#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE, and of the other files of the same tree, into the folder OUT
# bash make.sh --all OUT    writes all 72,953 files (12.7 GB)
set -eu
python3 -I -B "$(dirname "$0")/program/trees.py" "$1" "$2"
