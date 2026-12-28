#!/bin/bash
# bash make.sh MODULE OUT        writes the Lean text of MODULE (R1CP.C<n>.S<k>) to OUT/<its path>.lean
# bash make.sh --cell NAME OUT   writes all S files of one cell, for instance R1CP.C0
# PYTHON=... names another Python 3
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/make.py" "$@"
