#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean
# Needed: Python 3.8 or newer, nothing else.
set -eu
exec python3 -I -B "$(dirname "$0")/program/write.py" "$1" "$2"
