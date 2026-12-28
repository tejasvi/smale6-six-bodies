#!/bin/bash
# make.sh MODULE OUT              writes the Lean file of MODULE (and of all modules that share a tree with it) under OUT
# make.sh --all OUT [PROCESSES]   writes all 396,203 files, every tree once; called again it goes on where it stopped
# make.sh --sums FILE [PROCESSES] computes all files, writes none of them, and adds a line MODULE TAB SHA-256 for each to FILE
# Needs gcc, g++, FLINT 3 (made with 3.4.0), GMP, zstd; on Debian: apt install gcc g++ libflint-dev libgmp-dev zstd. The first call compiles the program into build/ (about 80 processor seconds) and writes the three samples with it. If a sample comes out otherwise, every call still writes its files, says so in one sentence and ends with code 3.
set -euo pipefail
case "${1:-}" in --all|ALL|all|--sums) [ $# -eq 2 ] || [ $# -eq 3 ];; *) [ $# -eq 2 ];; esac || { echo "usage: bash make.sh MODULE OUT  |  bash make.sh --all OUT [PROCESSES]  |  bash make.sh --sums FILE [PROCESSES]" >&2; exit 2; }
O=$(realpath -m -- "$2"); cd "$(dirname "$0")"; B="${BUILD:-$PWD/build}"
if [ ! -x "$B/boxes" ]; then mkdir -p "$B"; exec 9> "$B/lock"; flock 9; fi          # several first calls at once: one compiles, the others wait
if [ ! -x "$B/boxes" ]; then
  rm -f "$B/other_digits"
  (cd program && ls chart_*.c charts.c follow.c) | xargs -P "${JOBS:-4}" -I{} gcc -std=gnu17 -O2 -ffp-contract=off -c -o "$B/{}.o" "program/{}"
  g++ -std=c++20 -O2 -ffp-contract=off -Iprogram -o "$B/boxes.new" program/boxes.cpp "$B"/*.c.o -lflint -lgmp -lm -lpthread
  for s in samples/C143CORN/*.lean; do
    m=$(basename "$s" .lean); zstd -dcq data/boxes.tsv.zst | "$B/boxes.new" "C143CORN.$m" "$B/samples" > "$B/samples.log"
    cmp -s "$s" "$B/samples/C143CORN/$m.lean" || echo "$m" >> "$B/other_digits"
  done
  mv "$B/boxes.new" "$B/boxes"
fi
exec 9>&-
case "$1" in
  --all|ALL|all) zstd -dcq data/boxes.tsv.zst | "$B/boxes" --all "$O" "${3:-$(nproc)}";;
  --sums) zstd -dcq data/boxes.tsv.zst | "$B/boxes" --sums "$O" "${3:-$(nproc)}";;
  *) zstd -dcq data/boxes.tsv.zst | "$B/boxes" "$1" "$O";;
esac
if [ -s "$B/other_digits" ]; then
  echo "make.sh: written, but on this system the samples come out with other last digits than the published files: those were made with FLINT 3.4.0, see README.md" >&2; exit 3
fi
