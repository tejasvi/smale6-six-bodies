#!/bin/bash
# bash make.sh MODULE OUT       writes the Lean text of MODULE into the folder OUT, with all other files that come out of the same tree
# bash make.sh --all OUT LANES  writes all 154,459 files (LANES searches at the same time)
# bash make.sh --check SUMS LANES   makes all files in memory and holds them against a list of SHA-256 sums (module TAB sum)
set -eu
python3 -I -B "$(dirname "$0")/program/trees.py" "$@"
