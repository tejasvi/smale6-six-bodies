#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE (MMU_<tag>_.. or MMS_<tag>) at OUT/MODULE.lean, with all other files of its tile. PYTHON = a Python 3.13 with the packages of README.md (default python3); THREADS = processes (default half of the processors)
set -u; H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); exec "${PYTHON:-python3}" -B "$H/program/tile.py" "$1" "$2" ${THREADS:-}
