#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE and that of its partner (the same ten cells) into the folder OUT; further calls: program/cells.py
set -eu
exec python3 -I -B "$(dirname "$0")/program/cells.py" "$@"
