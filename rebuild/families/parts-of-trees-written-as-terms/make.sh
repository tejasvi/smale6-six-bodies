#!/bin/bash
# bash make.sh MODULE OUT [LANES]     writes the Lean text of MODULE, for instance EZH1G0PT2106501_470, to OUT/MODULE.lean
#   MODULE = @LIST: every module of the file LIST, one a line     MODULE = all: every file of this folder, with LANES processes
# Every text is compared with its published SHA-256; end code 3 = a text differs. Needs python3 (3.8 or later) and nothing else.
set -eu
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"
exec python3 -I -B "$here/program/write_files.py" "$1" "$2" "${3:-1}"
