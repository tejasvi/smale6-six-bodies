#!/bin/bash
# bash make.sh MODULE OUT                 writes the Lean text of one module to OUT/<its path>.lean
# bash make.sh --all OUT PROCESSES        writes all texts of the table
# bash make.sh --compare SUMS PROCESSES   writes nothing; makes the texts named in SUMS (a line: module TAB SHA-256) and compares
# bash make.sh --sums FILE PROCESSES      writes nothing but the SHA-256 of every text
# bash make.sh --list                     the names
# It needs Python 3.8 or later without packages (PYTHON=... names another one) and a C compiler (CC=..., otherwise cc).
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/make.py" "$@"
