#!/bin/bash
# bash make.sh MODULE OUT     the Lean text of MODULE then stands at OUT/<its path>.lean
# bash make.sh --part NAME OUT     all modules of one part, for instance HpH1bR.C6230R53
# Plain Python 3 is enough (PYTHON names another one; 3.13 or newer is much faster); nothing outside this folder is read.
D=$(cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -I -B "$D/program/make.py" "$@"
