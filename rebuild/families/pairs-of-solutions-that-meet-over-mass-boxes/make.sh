#!/bin/bash
# bash make.sh MODULE OUT              writes the Lean text of MODULE, for instance C143FoldHCZ2E2L2b0108x0x1M0, to OUT/MODULE.lean
# bash make.sh all OUT [BEGINNING ..]  writes every text, or those whose names begin so (C143FoldHBlk, C143FoldHCZ4, ..); LANES=8 in the environment: eight processes
# bash make.sh list FILE OUT           writes the modules named in FILE
# bash make.sh sums OUT [BEGINNING ..] writes no texts, only OUT/sums.tsv: module TAB SHA-256
# Every text is compared with its published SHA-256; end code 3 = a text differs. Needs python3 (3.8 or later) and a C compiler (cc, gcc or clang, or the one named in CC).
set -eu
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/write.py" "$@"
