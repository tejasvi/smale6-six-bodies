#!/bin/bash
# bash make.sh MODULE OUT             writes the Lean text of one module to OUT/<its path>.lean
# bash make.sh --all LIST OUT [JOBS]  the same for every module named in LIST, one name a line, JOBS at a time
# Needs python3 (3.8 or newer), no other library, no compiler.
exec python3 -B "$(dirname "$0")/program/write_files.py" "$@"
