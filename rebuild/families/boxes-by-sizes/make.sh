#!/bin/bash
# bash make.sh MODULE OUT       writes the Lean text of MODULE to OUT/<path of the module>.lean
# bash make.sh --all OUT        writes all texts (more than a million and a half files, some 33 GB)
# bash make.sh --names          prints the names of all modules
# bash make.sh --sums           prints MODULE TAB SHA-256 of its text for all modules and writes no file
set -eu
exec python3 -I -B "$(dirname "$0")/program/write_texts.py" "$@"
