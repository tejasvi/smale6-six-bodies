#!/bin/bash
# make.sh MODULE OUT      the Lean text of MODULE at OUT/<its path>.lean
# make.sh all OUT [N]     all texts, N at a time (about 190 GB)
# make.sh sums OUT [N]    no texts, only their SHA-256: OUT/sums.txt (module TAB SHA-256)
# Needs a C++17 compiler with 128-bit integers (g++, or CXX=clang++) and zstd; reads only this folder. The compiled program is kept in OUT/.work.
set -euo pipefail; export LC_ALL=C
[ $# -ge 2 ] || { echo "make.sh MODULE OUT   or   make.sh all OUT [N]   or   make.sh sums OUT [N]"; exit 2; }
M=$1; N=${3:-4}; mkdir -p "$2"; O=$(cd "$2" && pwd); cd "$(dirname "$0")"; W=$O/.work; mkdir -p "$W"
if [ ! -x "$W/tiles" ]; then
  F=; grep -q -w fma /proc/cpuinfo 2>/dev/null && F=-mfma        # faster where the processor has fused operations; the digits are the same without it
  ${CXX:-g++} -std=c++17 -O2 -ffp-contract=off $F -o "$W/tiles.$$" program/tiles.cpp && mv "$W/tiles.$$" "$W/tiles"
fi
case $M in
  all) "$W/tiles" data all "$O" "$N";;
  sums) "$W/tiles" data sums "$N" | sort > "$O/sums.txt";;
  *) "$W/tiles" data one "$M" "$O";;
esac
