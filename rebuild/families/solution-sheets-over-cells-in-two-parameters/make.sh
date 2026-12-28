#!/bin/bash
# bash make.sh MODULE OUT             writes the Lean text of one module to OUT/<its path>.lean
# bash make.sh --all LIST OUT [JOBS]  the same for every module named in LIST, one name a line
# Needs python3 and nothing else; 3.13 or newer is much faster (it has the fused step in its library).
exec python3 -B "$(dirname "$0")/program/write_text.py" "$@"
