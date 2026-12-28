#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh @LIST OUT       the same for every module named in the file LIST (one name a line)
set -eu
python3 -I -B "$(cd "$(dirname "$0")" && pwd)/program/write.py" "$1" "$2"
