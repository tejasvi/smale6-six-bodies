#!/bin/bash
# bash make.sh MODULE OUT        writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh all OUT [N]       writes the texts of all modules, with N processes
# needs python3 (another one: PYTHON=...) with its standard library, a C compiler (cc, or CC=...) and zstd
set -eu
D=$(cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -I -B "$D/program/cells.py" "$@"
