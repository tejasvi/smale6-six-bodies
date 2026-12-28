#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean; also  --cell SERIES CELL OUT  and  --all OUT
set -eu
exec python3 -I -B "$(dirname "$0")/program/write_text.py" "$@"
