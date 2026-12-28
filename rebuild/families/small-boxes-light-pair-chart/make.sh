#!/bin/bash
# bash make.sh MODULE OUT       the Lean text of MODULE, written to OUT/<path of the module>.lean
# bash make.sh --lot LOT OUT    all modules of one lot, for instance 000pmmn0006 (461 files, two minutes on one processor)
# bash make.sh --all OUT [P]    all 232,238 modules on P processors (some 61 GB of text)
# bash make.sh --sums [P]       module TAB SHA-256 of its text for all modules; writes no text
# bash make.sh --names          the names of all modules
# Python 3.8 or later with numpy (PYTHON=.. names another one) and a C compiler (CC=.., default cc); at the first call three small C files of program/ are compiled there.
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/make.py" "$@"
