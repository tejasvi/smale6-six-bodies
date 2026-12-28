#!/bin/bash
# bash make.sh MODULE OUT          the Lean text of MODULE then stands at OUT/<its path>.lean
# bash make.sh --part NAME OUT     all parts of one cell or excluded quarter
# Plain Python 3 is enough (PYTHON names another one); nothing outside this folder is read.
D=$(cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -I -B "$D/program/make.py" "$@"
