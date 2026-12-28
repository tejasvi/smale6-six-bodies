#!/bin/bash
# make.sh MODULE OUT, or make.sh all OUT [PROCESSES]: writes the Lean text of MODULE (or all 11,675 of them) below OUT; needs python3 (3.12 or newer) and nothing else
set -eu; out=$(realpath -m "$2"); cd "$(dirname "$0")"; exec "${PYTHON:-python3}" -I -B program/write_file.py "$1" "$out" ${3+"$3"}
