#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean file of MODULE to OUT/<its path>.lean
# bash make.sh ABOVE OUT    writes all files above the certificates of single boxes (seconds)
# bash make.sh ALL OUT 32   writes every file with 32 processes (about 70 processor hours)
# PYTHON=..: the interpreter; it needs mpmath
set -eu -o pipefail
mkdir -p "$2"
out=$(cd "$2" && pwd)
cd "$(dirname "$0")"
"${PYTHON:-python3}" -c 'import mpmath' 2> /dev/null || { echo "the program needs Python 3 with mpmath; PYTHON=... chooses the interpreter" >&2; exit 2; }
exec "${PYTHON:-python3}" -B program/make_text.py "$1" "$out" ${3:+"$3"}
