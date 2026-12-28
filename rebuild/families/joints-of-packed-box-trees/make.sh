#!/bin/bash
# bash make.sh MODULE OUT       writes the Lean text of MODULE to OUT/MODULE.lean
# bash make.sh @LIST OUT        the same for every module named in the file LIST, one name a line
# bash make.sh --all OUT [K N]  all 4,706 texts (K N: only every N-th, to run N calls side by side; the shares are K = 0 to N-1)
# bash make.sh --sums [K N]     writes nothing, prints module and SHA-256 of every text
# bash make.sh --names          prints the names of all modules
# Needs Python 3.8 or later and zstd. Reads only this folder.
set -eu
exec python3 -I -B "$(cd "$(dirname "$0")" && pwd)/program/write.py" "$@"
