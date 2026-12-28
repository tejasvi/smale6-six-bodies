#!/bin/bash
# bash make.sh MODULE OUT [LANES]     writes the Lean text of MODULE, for instance X12H2CTQXAS345_158 or GBIN1NC.SDNCLYKTrD58222V1, to OUT/MODULE.lean, a point in the name as a folder (OUT/GBIN1NC/SDNCLYKTrD58222V1.lean)
#   MODULE = a tree (X12H2CTQXAS345, GBIN1NC.SDNCLYKTr): all its files     MODULE = all: every file of this folder, with LANES processes     MODULE = sums: no texts, only OUT/sums.tsv (module TAB SHA-256)
# Every text is compared with its published SHA-256 (data/sums.tsv.xz); end code 3 = a text differs. Needs python3 (3.8 or later) and nothing else.
set -eu
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"
exec python3 -I -B "$here/program/write_files.py" "$1" "$2" "${3:-1}"
