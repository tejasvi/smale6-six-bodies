#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of the certificate MODULE to OUT/<its path>.lean
# needs Python 3 with mpmath, and zstd; PYTHON=/path/to/python3 names another interpreter
set -eu
exec "${PYTHON:-python3}" -I -B "$(cd "$(dirname "$0")" && pwd)/program/write_text.py" "$1" "$2"
