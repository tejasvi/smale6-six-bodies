#!/bin/sh
# make.sh MODULE OUT: writes the Lean text of one module to OUT/<path of the module>.lean.  Needs cc, python3 and zstd; code 3 = nothing written, this system gives other last digits.
exec python3 -B "$(dirname "$0")/program/write_lean.py" "$1" "$2"
