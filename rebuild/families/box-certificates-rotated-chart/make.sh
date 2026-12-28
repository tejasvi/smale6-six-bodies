#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of one module to OUT/<its path>.lean
# bash make.sh --all LIST OUT  the same for every module named in LIST, one name a line
exec python3 -I -B "$(dirname "$0")/program/write_text.py" "$@"
