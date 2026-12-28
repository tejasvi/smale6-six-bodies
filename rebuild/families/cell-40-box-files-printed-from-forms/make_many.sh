#!/bin/bash
# bash make_many.sh NAMES OUT [LANES]     the texts of all modules in the file NAMES (one name a line), with LANES processes; the forms are read once, each block of the table once
# End code 1 = a name is not here; all others are written
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec "${PYTHON:-python3}" -I -B "$here/program/print_names.py" "$1" "$2" "${3:-1}"
