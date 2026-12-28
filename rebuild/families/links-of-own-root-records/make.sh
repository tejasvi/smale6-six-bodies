#!/bin/bash
# bash make.sh MODULE OUT      the Lean text of MODULE, written to OUT/<its path>.lean. Needs python3 (or PYTHON=..), no package
set -eu; H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; "${PYTHON:-python3}" -B "$H/program/write_text.py" "$2" "$1"
