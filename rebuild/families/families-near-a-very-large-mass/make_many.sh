#!/bin/bash
# bash make_many.sh NAMES OUT [N]     writes the modules named in the file NAMES, one a line, with N processes (N not given: one a processor)
set -eu
exec python3 -I -B "$(dirname "$0")/program/kill_files.py" many "$@"
