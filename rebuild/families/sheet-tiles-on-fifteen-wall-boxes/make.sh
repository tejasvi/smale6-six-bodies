#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE to OUT/MODULE.lean ; make.sh all OUT [JOBS] : all texts. Python 3 alone; reads only this folder.
exec python3 -B "$(dirname "$0")/program/write_text.py" "$@"
