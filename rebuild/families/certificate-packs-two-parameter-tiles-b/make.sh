#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE to OUT/<its path>.lean (needs python3, 3.13 or later is much faster, and zstd; PYTHON=/path/of/python3 chooses another one)
here=$(dirname "$(readlink -f "$0")")
exec "${PYTHON:-python3}" -B "$here/program/write_text.py" "$here/data" "$1" "$2"
