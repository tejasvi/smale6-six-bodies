#!/bin/bash
# bash make.sh NAME OUT | bash make.sh @LIST OUT LANES | bash make.sh all OUT LANES
set -u
H="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"; [ $# -ge 2 ] || { sed -n '1,5p' "$H/program/make_texts.py"; exit 2; }
export MPMATH_NOGMPY=1 MPMATH_NOSAGE=1; unset MPMATH_SAGE   # mpmath computes with the whole numbers of Python: an installed gmpy2 (or Sage) would give it other cut-offs and some numbers other last digits
exec "${PYTHON:-python3}" -B "$H/program/make_texts.py" "$@"
