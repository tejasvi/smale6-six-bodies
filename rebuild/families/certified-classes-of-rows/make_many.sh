#!/bin/bash
# bash make_many.sh NAMES OUT [LANES]: NAMES = a file with one module name a line; writes all of them, LANES tables side by side (one a processor if not given)
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
. "$here/program/tubes.sh"
exec python3 -I -B "$here/program/write_records.py" "$here/data" "$t" "@$1" "$2" "${3:-$(env -u OMP_NUM_THREADS nproc)}"
