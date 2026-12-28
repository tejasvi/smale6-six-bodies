#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE below the folder OUT (a package, blocks of data/index.tsv such as 0-11, or all in place of MODULE: all their files)
# RUN_DIR = a working copy that build.sh has made, for many calls; without it one is made and thrown away. PYTHON = another Python 3. JOBS = number of processes.
set -eu
PY=${PYTHON:-python3}; $PY -I -c 'import numpy, mpmath, sympy, flint' 2> /dev/null || { echo "make.sh: $PY needs numpy, mpmath, sympy and python-flint (PYTHON=... names another one)" >&2; exit 2; }
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); mkdir -p "$2"; OUT=$(cd "$2" && pwd)
if [ -n "${RUN_DIR:-}" ]; then RUN=$RUN_DIR; else RUN=$(mktemp -d); trap 'rm -rf "$RUN"' EXIT; fi
[ -e "$RUN/chain" ] || PYTHON=$PY bash "$here/program/build.sh" "$RUN" >&2
$PY -B "$here/program/make.py" "$here" "$(cd "$RUN" && pwd)" "$OUT" "$1"
