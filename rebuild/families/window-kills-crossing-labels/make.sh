#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean file of MODULE to OUT/<its path>.lean, with the other files of the same item
# bash make.sh ALL OUT LANES   writes all files (some 500 processor hours)
# bash make.sh --names         prints the names of all modules
# PROCS=n: the search of one item uses n processes; the text does not depend on it.  Python 3 and nothing else is needed.
set -eu
exec python3 -I -B "$(dirname "$0")/program/write_item.py" "$@"
