#!/bin/bash
# bash make.sh MODULE OUT [PROCESSES]     writes the Lean text of MODULE, for instance X29R154N016_m004, to OUT/MODULE.lean
#   MODULE = X29R<r>N<n>: all files of this group     MODULE = @FILE: the modules and groups named in FILE, one a line
#   MODULE = all: every file of this folder           MODULE = sums: no texts, only OUT/sums.tsv (module TAB SHA-256)
# Every text is compared with its SHA-256 (data/sums.tsv.xz); end code 3 = a text differs. Needs python3 (3.8 or later) and nothing else.
set -eu
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"
exec python3 -I -B "$here/program/write_files.py" "$1" "$2" "${3:-1}"
