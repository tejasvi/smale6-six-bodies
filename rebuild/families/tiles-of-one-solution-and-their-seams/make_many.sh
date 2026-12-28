#!/bin/bash
# bash make_many.sh NAMES OUT  writes the text of every module named in the file NAMES (one a line), LANES processes side by side (default: one a processor)
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd); N=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
exec "${PYTHON:-python3}" -I -B "$H/program/make.py" --many "$N" "$O"
