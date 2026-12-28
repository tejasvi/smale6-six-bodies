#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/MODULE.lean (other texts of the same tile may stand there too)
# bash make.sh --tile NAME OUT     writes all texts of one of the 187 tiles, on all processors (or WORKERS=8 bash make.sh ..)
# bash make.sh --names             prints the names of all modules
set -eu
export MPMATH_NOGMPY=1
exec python3 -B "$(dirname "$0")/program/write_tiles.py" "$@"
