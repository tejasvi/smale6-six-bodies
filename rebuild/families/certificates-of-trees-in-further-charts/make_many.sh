#!/bin/bash
# bash make_many.sh NAMES OUT [LANES]     the texts of all modules in the file NAMES (one name a line), with LANES processes; each is held against its published SHA-256
# End code 3 = one differs, 1 = a name is not here; all others are written
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec "${PYTHON:-python3}" -I -B "$here/program/write_names.py" "$1" "$2" "${3:-1}"
