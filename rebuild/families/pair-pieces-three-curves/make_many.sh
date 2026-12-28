#!/bin/bash
# make_many.sh NAMES OUT [N]: the texts of all modules named in the file NAMES (one a line) on N processes (N not given: all processors)
set -eu
exec "${PYTHON:-python3}" -B "$(dirname "$0")/program/write.py" "$2" --list "$1" "${3:-$(env -u OMP_NUM_THREADS nproc)}"
