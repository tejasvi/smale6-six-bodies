#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/MODULE.lean (and with it all other files of the same box)
# bash make.sh --tile NAME OUT     writes all texts of one of the 85 tiles, one process a box, on all processors (or WORKERS=8 bash make.sh ..)
# bash make.sh --all OUT           writes all 68,472 texts
# bash make.sh --boxes             prints the 2,192 boxes with their settings
set -eu
export MPMATH_NOGMPY=1
exec python3 -B "$(dirname "$0")/program/write_boxes.py" "$@"
