#!/bin/bash
# make.sh MODULE OUT: writes OUT/MODULE.lean. Needs python3 only (no other library).
set -eu
H=$(cd "$(dirname "$0")" && pwd); exec python3 -B "$H/program/make_file.py" "$1" "$2"
