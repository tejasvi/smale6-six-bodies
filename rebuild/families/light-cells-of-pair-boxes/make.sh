#!/bin/bash
# bash make.sh MODULE OUT       writes OUT/<path of MODULE>.lean
# bash make.sh --list FILE OUT | --all OUT [LANES] | --sums [LANES] | --names      see program/pair_cells.py
exec python3 -I -B "$(dirname "$0")/program/pair_cells.py" "$@"
