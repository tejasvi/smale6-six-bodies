#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE (a module of the package Q2SM) to OUT/<its path>.lean
# bash make.sh all OUT [LANES]     writes all of them
# Needs python3 (3.9 or newer) and, for closing modules and parts, gcc and g++ on x86-64, see README.md.
set -eu
export PYTHONDONTWRITEBYTECODE=1
exec "${PYTHON:-python3}" "$(cd "$(dirname "$0")" && pwd)/program/print_texts.py" "$@"
