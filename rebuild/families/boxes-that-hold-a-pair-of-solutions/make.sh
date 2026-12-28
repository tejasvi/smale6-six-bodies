#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE (a module of the package PZPB) to OUT/<its path>.lean
# bash make.sh all OUT [LANES]     writes all of them
# Needs python3 (3.9 or newer) and a C++ compiler, see README.md.
set -eu
export PYTHONDONTWRITEBYTECODE=1
exec "${PYTHON:-python3}" "$(cd "$(dirname "$0")" && pwd)/program/print_texts.py" "$@"
