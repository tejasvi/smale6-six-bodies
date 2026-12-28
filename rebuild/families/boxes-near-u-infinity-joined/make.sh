#!/bin/bash
# bash make.sh MODULE OUT              writes the Lean text of MODULE, for instance UG000_00001_s000, to OUT/MODULE.lean
# bash make.sh all OUT [BEGINNING ..]  writes every text, or those whose names begin so (UT, UG01, ..); LANES=8 in the environment: eight processes
# bash make.sh list FILE OUT           writes the modules named in FILE
# bash make.sh sums OUT [BEGINNING ..] writes no texts, only OUT/sums.tsv: module TAB SHA-256
# Every text is compared with its published SHA-256; end code 3 = a text differs. Needs python3 (3.8 or later) and nothing else.
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/write.py" "$@"
