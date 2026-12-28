#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE into the folder OUT (needs python3 and zstd, nothing else)
set -eu
mkdir -p "$2"; OUT=$(cd "$2" && pwd); cd "$(dirname "$0")"; exec python3 -I -B program/make_one.py "$1" "$OUT"
