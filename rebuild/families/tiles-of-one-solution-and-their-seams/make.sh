#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean
# needs Python 3.9 or later (nothing else) and a C compiler (CC, default cc); PYTHON = another Python
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd)
exec "${PYTHON:-python3}" -I -B "$H/program/make.py" "$1" "$O"
