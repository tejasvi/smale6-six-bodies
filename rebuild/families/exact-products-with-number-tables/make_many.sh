#!/bin/bash
# make_many.sh NAMES OUT [LANES]: writes every file named in NAMES (one module name a line), LANES at the same time (all processors if nothing is said)
set -eu
H=$(cd "$(dirname "$0")" && pwd); P=${3:-$(env -u OMP_NUM_THREADS nproc)}; mkdir -p "$2"; O=$(cd "$2" && pwd)
xargs -r -d '\n' -a "$1" -P "$P" -I{} bash "$H/make.sh" {} "$O"
