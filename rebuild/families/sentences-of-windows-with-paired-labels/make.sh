#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE, written to OUT/<path of the module>.lean (needs python3 and zstd, nothing else)
set -eu; exec python3 -I -B "$(dirname "$0")/program/write.py" "$@"
