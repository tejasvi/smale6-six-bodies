#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh all OUT [LANES]     writes all texts (some 30 GB); prints  module TAB SHA-256
# With a C compiler (gcc, or CC=...) the numbers come from a C program that program/make_c.py writes and that is compiled into a folder of its own, which goes away again
# (FIXED_LIB=/path/of/the/library skips that). Without a compiler they come from program/fixed.py, which needs numpy: the same numbers, some sixteen times slower.
set -e
D=$(cd "$(dirname "$0")" && pwd)
T=$(mktemp -d); trap 'rm -r "$T"' EXIT
if [ -z "$FIXED_LIB" ] && type -P "${CC:-gcc}" > "$T/cc"; then
  python3 -I -B "$D/program/make_c.py" "$T/fixed.c" $(python3 -I -B "$D/program/cells.py" -c "$1")
  for m in -march=native ""; do "${CC:-gcc}" -O1 -ftree-vectorize $m -ffp-contract=off -fPIC -shared -o "$T/fixed.so" "$T/fixed.c" -lm 2> "$T/err" && break; done
  if [ -s "$T/fixed.so" ]; then export FIXED_LIB=$T/fixed.so; else head -n 5 "$T/err" >&2; echo "no C library: the numbers are computed by numpy" >&2; fi
fi
if [ "$1" = all ]; then python3 -B "$D/program/cells.py" -l all "$2" "${3:-$(nproc)}"; else python3 -B "$D/program/cells.py" "$1" "$2"; fi
