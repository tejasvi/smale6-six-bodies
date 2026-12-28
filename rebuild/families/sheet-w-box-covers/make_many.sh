#!/bin/bash
# make_many.sh NAMES OUT [LANES]: writes every file named in NAMES (one module name a line); each run is done once and writes all its files; LANES runs at the same time (all processors if nothing is said)
set -eu -o pipefail
H=$(cd "$(dirname "$0")" && pwd); P=${3:-$(env -u OMP_NUM_THREADS nproc)}; mkdir -p "$2"; O=$(cd "$2" && pwd)
awk -F'\t' 'NR==FNR{if ($0 !~ /^#/) t[$1]=($3=="early")?"early " $2:$1; next} {m=$1; r=m; sub(/_[0-9][0-9][0-9]$/,"",r); k=(m in t)?t[m]:r; if (!s[k]++) print m}' "$H/data/runs.tsv" "$1" | {
  read -r a || exit 0; bash "$H/make.sh" "$a" "$O" || [ $? = 3 ]     # the first one alone: it builds the check program
  xargs -r -d '\n' -P "$P" -I{} bash "$H/make.sh" {} "$O"; }
