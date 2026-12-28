#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of one module of the pair certificates to OUT/<path>.lean
# needs python3 with numpy and mpmath, zstd, and for speed only python-flint and a C compiler. PYTHON=... chooses the interpreter; LANES=... the processors for a data bundle (else all)
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu; cd "$(dirname "$0")"; exec "${PYTHON:-python3}" -B program/make.py "$1" "$2"
