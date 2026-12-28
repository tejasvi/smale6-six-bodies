#!/bin/bash
# bash make.sh MODULE OUT : the Lean text of MODULE at OUT/MODULE.lean, and the other files of its piece
exec python3 -I -B "$(dirname "$0")/program/run.py" "$1" "$2"
