#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh @LIST OUT [LANES]   every module of the file LIST, one name a line
# Needs OUT/NPGPML/<leaf>RecV1.lean, the record of the leaf, from the folder near-pair-leaves (or near-root-leaves-own-boxes); the program names the file when it is missing.
# Ends with code 0 when the text is the published one, 3 when its last digits differ, 1 when it is not written.
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/disc.py" "$@"
