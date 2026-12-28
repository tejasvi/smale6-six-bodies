#!/bin/bash
# bash make.sh MODULE OUT           writes the Lean text of MODULE, for instance H5Pw1bB1g_1350a22b_m000, to OUT/MODULE.lean
# bash make.sh PART OUT [LANES]     PART = the name up to a "_", for instance H5Pw1bB1g_1350a22b or H5Pw1bB1g: all files that begin with it
# bash make.sh all OUT [LANES]      every file of this folder, with LANES processes
# bash make.sh sums OUT [LANES]     no texts, only OUT/sums.tsv (module TAB SHA-256)
# Every text is held against its published SHA-256; end code 3 = one differs. Needs python3 (another one: PYTHON=...) with its standard library, nothing else.
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec "${PYTHON:-python3}" -I -B "$here/program/write_files.py" "$1" "$2" "${3:-1}"
