#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/MODULE.lean
# bash make.sh --tile PREFIX OUT [PROCESSES]   writes all files of one tile
set -eu
export MPMATH_NOGMPY=1 MPMATH_NOSAGE=1; unset MPMATH_SAGE   # mpmath computes with the whole numbers of Python: an installed gmpy2 (or Sage) would give it other cut-offs and some numbers other last digits
exec python3 -I -B "$(dirname "$0")/program/case1.py" "$@"
