#!/bin/bash
# bash make.sh MODULE OUT              writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh all OUT [LEAF ..]       writes every text, or those of the leaves whose names begin so; LANES=8 in the environment: eight processes
# bash make.sh list FILE OUT           writes the modules named in FILE
set -eu
exec "${PYTHON:-python3}" -B "$(dirname "$0")/program/write.py" "$@"
