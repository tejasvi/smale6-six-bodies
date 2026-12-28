#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<path of the module>.lean
# needs python3 (another one: PYTHON=...) with its standard library, and a C compiler (cc, or CC=...)
set -eu
D=$(cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -I -B "$D/program/tube_texts.py" "$1" "$2"
