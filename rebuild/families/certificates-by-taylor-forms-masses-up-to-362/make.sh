#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh ALL OUT [LANES]     writes the texts of all 8,999 modules
# bash make.sh CHECK [LANES]       makes all texts, writes nothing, compares every sum
set -eu
here=$(cd "$(dirname "$0")" && pwd)
"${PYTHON:-python3}" -B "$here/program/make.py" "$@"
