#!/bin/bash
# make_many.sh NAMES OUT [LANES]: every file named in NAMES (one module name a line); each curve is run once and gives all its files
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); P=${3:-$(env -u OMP_NUM_THREADS nproc)}; mkdir -p "$2"; O=$(cd "$2" && pwd)
sed 's/\.Box[0-9]*$//' "$1" | sort -u | xargs -r -d '\n' -P "$P" -I{} python3 -B "$H/program/make_file.py" --folder {} "$O"
