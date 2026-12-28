#!/bin/bash
# bash make_many.sh NAMES OUT [PROCESSES]   writes the Lean texts of all modules that stand in the file NAMES (one a line) into OUT, in one go
set -eu
N=$(realpath "$1"); O=$(realpath -m "$2"); H=$(cd "$(dirname "$0")" && pwd)
python3 -I -B "$H/program/write.py" many "$N" "$O" "${3:-$(nproc)}"
