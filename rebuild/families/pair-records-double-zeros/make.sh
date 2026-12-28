#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE (NPMP1.SP.*) to OUT/<its path>.lean; Python 3.8 or later, nothing else
set -eu
exec python3 -I -B "$(dirname "$0")/program/pair_record.py" "$1" "$2"
