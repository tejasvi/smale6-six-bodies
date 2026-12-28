#!/bin/bash
# bash make.sh MODULE OUT       writes OUT/R0Coll/<name>.lean
# bash make.sh all OUT [LANES]  writes all modules and compares each with its SHA-256; with - in place of OUT it only compares
# needs: python3 with numpy, gcc, zstd (see README.md)
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
[ $# -ge 2 ] || { echo "usage: bash make.sh MODULE OUT"; exit 2; }
exec "${PYTHON:-python3}" -B "$HERE/program/write_tubes.py" "$2" "$1" ${3:+"$3"}
