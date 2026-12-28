#!/bin/bash
# bash make_many.sh NAMES OUT [WORKERS]     the texts of all modules in the file NAMES (one name a line), with WORKERS processes
# End code 1 = a name is not here; all others are written
set -eu
H=$(cd "$(dirname "$0")" && pwd)
python3 -I -B -c 'import sys; sys.path.insert(0, sys.argv.pop(1)); import make_names; make_names.main()' "$H/program" "$H/data" "$1" "$2" "${3:-1}"
