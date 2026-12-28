#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean file of MODULE to OUT/<its path>.lean
# bash make.sh ALL OUT      writes all files of all boxes
set -eu -o pipefail
mkdir -p "$2"
out=$(cd "$2" && pwd)
m=$1
cd "$(dirname "$0")"
one() { [ -s "data/$1.tab.zst" ] || { echo "no table for the box $1" >&2; exit 2; }; zstd -q -dc --long=27 "data/$1.tab.zst" | python3 -B program/print_set.py - "$out" ${2:+"$2"}; }
case "$m" in
  ALL) for f in data/*.tab.zst; do b=${f#data/}; one "${b%.tab.zst}"; done ;;
  NPXLC1.OAP.*.*.*) b=${m#NPXLC1.OAP.}; one "${b%.*}" "$m" ;;
  *) echo "this program writes no file $m" >&2; exit 2 ;;
esac
