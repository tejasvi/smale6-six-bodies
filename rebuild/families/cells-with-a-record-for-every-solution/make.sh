#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE to OUT/<its path>.lean (one second for a file with records)
# needs Python 3.11 or later with numpy: python3 in the PATH, or PYTHON=/path/to/python3 (versions in README.md)
set -eu
here=$(cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -B "$here/program/write.py" "$2" "$1"
