#!/bin/bash
# bash make.sh MODULE OUT [PROCESSES]     writes the Lean text of MODULE, for instance TFC_f2_c00003, to OUT/MODULE.lean
#   MODULE = a tree (TFC_f2, TKC_f1qh0286), or the joins of a cover (NSVTopTFC_f2): all its files     MODULE = @FILE: the modules, trees and covers named in FILE, one a line
#   MODULE = all: every file of this folder     MODULE = sums: no texts, only OUT/sums.tsv (module TAB SHA-256)
# Every text is compared with its SHA-256 (data/sums.tsv.xz); end code 3 = a text differs. Needs python3 (3.8 or later) and nothing else.
set -eu
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"
exec python3 -I -B "$here/program/write_files.py" "$1" "$2" "${3:-1}"
