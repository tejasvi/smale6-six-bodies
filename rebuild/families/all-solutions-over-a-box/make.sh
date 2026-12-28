#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE, and of the other files of the same cell, into the folder OUT
set -eu
python3 -B "$(dirname "$0")/program/make_cell.py" "$1" "$2"
