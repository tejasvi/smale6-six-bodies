#!/bin/bash
# bash make.sh MODULE OUT       writes OUT/<path of MODULE>.lean
# bash make.sh --list FILE OUT [LANES] | --all OUT [LANES] | --sums [LANES] | --names      see program/cells.py
# PYTHON: the python with numpy, if it is not python3
exec "${PYTHON:-python3}" -I -B "$(dirname "$0")/program/cells.py" "$@"
