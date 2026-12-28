#!/bin/bash
# make.sh MODULE OUT: write the Lean text of one module S0SP.<row>_R<root>.b<number> to OUT/S0SP/<row>_R<root>/b<number>.lean
# program/tubes.cpp is compiled once, to OUT/.tools/tubes (CXX = the compiler, g++ if not set). Without a compiler, or with TUBES=python, program/tubes.py does the same work in plain Python. TUBES=FILE takes a compiled one.
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
case "$1" in S0SP.*.b[0-9]*) ;; *) echo "make.sh: only modules S0SP.<row>_R<root>.b<number>" >&2; exit 2;; esac
. "$here/program/tubes.sh"
exec python3 -I -B "$here/program/write_records.py" "$here/data" "$t" "${1#S0SP.}" "$2"
