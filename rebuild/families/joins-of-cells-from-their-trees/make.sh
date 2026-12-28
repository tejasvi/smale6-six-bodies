#!/bin/bash
# bash make.sh MODULE OUT [PROCESSES]     writes the Lean text of MODULE, for instance X29R388N021G, to OUT/MODULE.lean
#   MODULE = a series (UYZp48GlueS, W0FYC0B1AGlueU, X29R, SQ3H): all its files     MODULE = @FILE: the modules and series named in FILE, one a line
#   MODULE = all: every file of this folder     MODULE = sums: no texts, only OUT/sums.tsv (module TAB SHA-256)
# Every text is compared with its SHA-256 (data/sums.tsv.xz); end code 3 = a text differs. Needs python3 (3.8 or later) and nothing else.
set -eu
here=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"
exec python3 -I -B "$here/program/write_files.py" "$1" "$2" "${3:-1}"
