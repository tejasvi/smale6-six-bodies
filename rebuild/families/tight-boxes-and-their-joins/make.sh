#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh ALL OUT [JOBS]      writes all texts of this folder
# bash make.sh CHECK [JOBS]        makes all texts, writes nothing, compares every SHA-256 with data/sums.tsv.xz
# bash make.sh NAMES               prints the names of all modules
set -eu
here=$(cd "$(dirname "$0")" && pwd)
exec python3 -I -B "$here/program/fill.py" "$here/data" "$@"
