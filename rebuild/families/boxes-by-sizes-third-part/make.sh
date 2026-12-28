#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/<path of the module>.lean
# bash make.sh --list NAMES OUT    the same for all modules named in the file NAMES (one a line)
# bash make.sh --all OUT [JOBS]    writes all texts
# bash make.sh --names             prints the names of all modules
# bash make.sh --sums [JOBS]       prints MODULE TAB SHA-256 of its text for all modules and writes no file
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/write_texts.py" "$@"
