#!/bin/bash
# bash make.sh MODULE OUT [LANES]     writes the Lean text of MODULE, for instance W0AL_a_p_z_s22_C5, to OUT/MODULE.lean
#   MODULE = a part of a lane (W0AL_a_p_z_s22): all its files     MODULE = @FILE: the modules and parts named in FILE, one a line     MODULE = all: every file of this folder, with LANES processes
#   MODULE = sums: no texts, only OUT/sums.tsv (module TAB SHA-256)
# Every text is compared with its SHA-256 (data/sums.tsv.xz); end code 3 = a text differs. Needs python3 (3.8 or later) and nothing else.
set -eu
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"
exec python3 -I -B "$here/program/write_files.py" "$1" "$2" "${3:-1}"
