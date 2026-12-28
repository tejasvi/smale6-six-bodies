#!/bin/bash
# make_many.sh NAMES OUT [JOBS] : writes every module that is named in the file NAMES, one a line; each side is computed once,
# JOBS sides at a time (default: as many as there are processors, .6 GB each)
set -eu
J=${3:-$(env -u OMP_NUM_THREADS nproc)}
exec bash "$(dirname "$0")/make.sh" "list:$1" "$2" "$J"
