#!/bin/bash
# bash make.sh MODULE OUT           writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh all OUT [PART PARTS]  writes every text, or one of PARTS equal shares (PART from 0 to PARTS - 1)
# needs Python 3.8 or later and nothing else (PYTHON=... names another one)
set -eu
exec "${PYTHON:-python3}" -I -B "$(cd "$(dirname "$0")" && pwd)/program/write_text.py" "$@"
