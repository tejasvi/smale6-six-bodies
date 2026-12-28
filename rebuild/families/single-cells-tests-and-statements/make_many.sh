#!/bin/bash
# bash make_many.sh NAMES OUT [LANES]     the texts of all modules in the file NAMES (one name a line), with LANES processes, at most one a data file
# End code 1 = a name is not here; all others are written
set -eu
H=$(cd "$(dirname "$0")" && pwd)
python3 -I -B "$H/program/write_names.py" "$H/data" "$1" "$2" "${3:-1}"
