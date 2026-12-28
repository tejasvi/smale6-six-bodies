#!/bin/bash
# bash make_many.sh NAMES OUT [LANES]     writes every module named in the file NAMES (one a line), on LANES processors (default: all); files that share a block of the table are made together
exec python3 -I -B "$(dirname "$0")/program/light_cells.py" --list "$1" "$2" "${3:-$(nproc)}"
