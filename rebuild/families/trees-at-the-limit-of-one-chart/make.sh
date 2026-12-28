#!/bin/bash
# bash make.sh MODULE OUT          the Lean text of MODULE then stands at OUT/<its path>.lean
# bash make.sh --part NAME OUT     one column with all its parts, for instance AL2E3ZPR1E3y02536c0
# Plain Python 3 is enough (PYTHON names another one); nothing outside this folder is read.
D=$(cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -I -B "$D/program/make.py" "$@"
