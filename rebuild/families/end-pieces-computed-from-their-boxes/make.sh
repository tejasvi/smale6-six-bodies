#!/bin/bash
# bash make.sh MODULE OUT       writes the Lean text of MODULE to OUT/<its path>.lean (one to four seconds)
# bash make.sh --all OUT 16     all texts, 16 processes side by side
# bash make.sh --names          the names of all modules
# needs Python 3 with numpy and mpmath: python3 in the PATH, or PYTHON=/path/to/python3; nothing outside this folder is read
set -eu
here=$(cd "$(dirname "$0")" && pwd)
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
case "${1:-}" in
  ""|-h|--help) sed -n '2,5p' "$0"; exit 1;;
  *) exec "${PYTHON:-python3}" -B "$here/program/make.py" "$@";;
esac
