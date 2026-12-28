#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh @LIST OUT           the same for every module named in the file LIST, one name a line
# bash make.sh --all OUT [K N]     all 49,056 texts (K N: only every N-th, to run N calls side by side; the shares are K = 0 to N-1)
# bash make.sh --sums OUT [K N]    writes nothing, prints module and SHA-256 of every text
# OUT has to hold the texts of the certificates FARZC that the files read (folder certificates-far-region). Needs Python 3.8 or later and zstd.
set -eu
exec python3 -I -B "$(cd "$(dirname "$0")" && pwd)/program/write.py" "$@"
