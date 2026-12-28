#!/bin/bash
# bash make.sh MODULE OUT        writes the Lean text of MODULE (<cell>.S<k>) to OUT/<its path>.lean
# bash make.sh --cell NAME OUT   writes all S files of one cell, for instance HpH2P.Mz2063
# PYTHON=... names another Python 3; from 3.13 on it is fast
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/make.py" "$@"
