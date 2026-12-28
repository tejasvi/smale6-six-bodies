#!/bin/bash
# bash make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean
set -eu
python3 -I -B "$(dirname "$0")/program/make_text.py" "$1" "$2"
