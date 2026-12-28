#!/bin/bash
# bash make_many.sh NAMES OUT [LANES]      writes all modules named in the file NAMES (one a line), on all processors or on LANES of them
set -eu
exec python3 -I -B "$(dirname "$0")/program/write.py" -many "$1" "$2" ${3:-}
