#!/bin/bash
# bash make.sh MODULE OUT         the Lean text of MODULE then stands at OUT/<its path>.lean
# bash make.sh --part BATCH OUT   all files of one batch, for instance T01A20
# bash make.sh --all OUT [JOBS]   all files, with JOBS processes side by side
# Plain Python 3 is enough (PYTHON names another one); nothing outside this folder is read.
D=$(cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -I -B "$D/program/make.py" "$@"
