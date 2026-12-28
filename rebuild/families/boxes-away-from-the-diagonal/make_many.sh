#!/bin/bash
# make_many.sh NAMES OUT [N]: the texts of all modules named in the file NAMES (one a line) on N processes (N not given: all processors)
set -eu
exec python3 -I -B "$(dirname "$0")/program/sheet_text.py" --list "$@"
