#!/bin/bash
# bash make.sh MODULE OUT        writes the Lean text of MODULE into the folder OUT
# bash make.sh @NAMES OUT        the modules that the file NAMES lists, one a line
# bash make.sh --all OUT [JOBS]  all files, with JOBS processes
set -eu
exec python3 -I -B "$(dirname "$0")/program/make.py" "$@"
