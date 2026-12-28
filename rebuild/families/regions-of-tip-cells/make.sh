#!/bin/bash
# bash make.sh MODULE OUT       writes OUT/<path of MODULE>.lean
# bash make.sh --list FILE OUT  every module named in FILE (one a line)
# bash make.sh --all OUT [LANES]  every module of the table, on LANES processors (default 1)
# bash make.sh --sums [LANES]     module TAB SHA-256 of its text for every module of the table, writes nothing
# bash make.sh --names          the names of all modules of the table
exec python3 -I -B "$(dirname "$0")/program/region_texts.py" "$@"
