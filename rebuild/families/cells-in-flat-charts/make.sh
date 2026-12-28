#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE, and with it all texts of its cell, below OUT. Needs python 3.12 or later with numpy 2.5.3, a C compiler, and an x86-64 processor with AVX-512 (AVX2 is enough for the cells of kind d and for the files of the charts)
set -eu; H=$(cd "$(dirname "$0")" && pwd); PY=${PYTHON:-python3}; "$PY" -c 'import numpy' 2> /dev/null || { echo "python with numpy is needed (PYTHON=... names it)"; exit 2; }
. "$H/program/processor_note.sh"
exec "$PY" -B "$H/program/make_cell.py" "$1" "$2"
