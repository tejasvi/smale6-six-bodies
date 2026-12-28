#!/bin/bash
# make.sh MODULE OUT: writes the text of MODULE and the slabs of numbers that Lean reads while it compiles it. Start Lean inside OUT. Needs python3 (3.9 or later, nothing else) and zstd.
set -eu
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; python3 -I -B "$H/program/lay.py" <(printf '%s\n' "$1") "$2" 1
