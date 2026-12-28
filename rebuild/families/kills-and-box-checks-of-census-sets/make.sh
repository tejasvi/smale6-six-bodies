#!/bin/bash
# bash make.sh MODULE OUT              writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh all OUT [SUMS] [0]      writes all texts, holds them against a list of sums (module TAB SHA-256), with 0 keeps nothing
# needs python3 (another one: PYTHON=...) with its standard library, nothing else
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec "${PYTHON:-python3}" -I -B "$here/program/print_files.py" "$@"
