#!/bin/bash
# bash make.sh MODULE OUT : the Lean text of MODULE, written to OUT/<path of the module>.lean (needs Python 3; before Python 3.14 also the program zstd)
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/make_file.py" "$1" "$2"
