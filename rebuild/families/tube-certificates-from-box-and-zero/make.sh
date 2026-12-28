#!/bin/sh
# make.sh MODULE OUT: writes the Lean text of one module, certificates or kills, to OUT/<path of the module>.lean.  Needs cc, python3 and zstd; code 3 = nothing written, this system gives other last digits.
case "$1" in *K.K[CV]*) p=kills/write_kills.py;; *) p=write_lean.py;; esac
exec python3 -B "$(dirname "$0")/program/$p" "$1" "$2"
