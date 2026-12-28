#!/bin/bash
# make.sh MODULE OUT    writes the Lean text of MODULE to OUT/<its path>.lean
d="$(dirname "$0")"; exec python3 -I -B "$d/program/fill.py" "$d/data" "$1" "$2"
