#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<path of the module>.lean (some three seconds)
# bash make.sh LIST OUT 64 : writes every module named in the file LIST, 64 processes side by side
# needs python3 (another one: PYTHON=...) with its standard library, and a C compiler (cc, or CC=...)
set -eu
D=$(cd "$(dirname "$0")" && pwd)
if [ -f "$1" ]; then exec "${PYTHON:-python3}" -I -B "$D/program/cell_texts.py" --list "$1" "$2" "${3:-1}"; fi
exec "${PYTHON:-python3}" -I -B "$D/program/cell_texts.py" "$1" "$2"
