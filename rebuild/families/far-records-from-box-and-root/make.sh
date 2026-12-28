#!/bin/bash
# make.sh MODULE OUT: writes the text of one module of this folder to OUT/<path of the module>.lean
exec python3 -B "$(dirname "$0")/program/write.py" "$1" "$2"
