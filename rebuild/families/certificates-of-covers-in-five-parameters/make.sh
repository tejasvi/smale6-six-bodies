#!/bin/bash
# bash make.sh MODULE OUT [LANES]     writes the Lean text of MODULE, for instance NSH2KZB2pmDq2_100030, to OUT/MODULE.lean
#   MODULE = a tree (NSH2KZB2pmDq2): all its files     MODULE = all: every file of this folder, with LANES processes     MODULE = sums: no texts, only OUT/sums.tsv (module TAB SHA-256)
# Every text is compared with its published SHA-256 (data/sums.tsv.xz); end code 3 = a text differs. Needs python3 (3.8 or later) and nothing else.
set -eu
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"
exec python3 -I -B "$here/program/write_files.py" "$1" "$2" "${3:-1}"
