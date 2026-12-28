#!/bin/bash
# bash make.sh MODULE OUT             writes the Lean text of one module to OUT/<its path>.lean
# bash make.sh --all LIST OUT [JOBS]  the same for every module named in LIST, one name a line
# Needs python3 (3.13 or newer; older ones from 3.8 on give the same texts, more slowly) and nothing else.
exec python3 -B "$(dirname "$0")/program/write_text.py" "$@"
