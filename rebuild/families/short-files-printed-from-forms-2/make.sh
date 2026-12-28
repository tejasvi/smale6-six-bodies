#!/bin/bash
# bash make.sh MODULE OUT                      writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh all OUT [LANES] [LIST] [0]      every file of this folder, with LANES processes; LIST = a list of sums (module TAB SHA-256): every text is held against it; 0: nothing is kept
# bash make.sh sums OUT [LANES]                no files, only OUT/sums.tsv (module TAB SHA-256)
# End code 3 = a text differs from the list. Needs python3 (another one: PYTHON=...) with its standard library, nothing else.
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec "${PYTHON:-python3}" -I -B "$here/program/print_files.py" "$@"
