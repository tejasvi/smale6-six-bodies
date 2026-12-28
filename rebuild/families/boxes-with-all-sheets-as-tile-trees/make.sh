#!/bin/bash
# bash make.sh MODULE OUT [PROCESSES]      writes the Lean text of MODULE (and of the other files of the same box) into the folder OUT
set -eu
D="$(cd "$(dirname "$0")" && pwd)"; P="${PYTHON:-python3}"
[ ! -e "$2/$1.lean" ] || exit 0
case "$1" in
  HXLC_*) S=make_box.py ;;
  HXLH_*) S=make_strips.py ;;
  HXLD_*) exec "$P" -B "$D/program/fill.py" "$D/data/last" "$1" "$2" ;;
  *) echo "no module of this folder: $1" >&2; exit 1 ;;
esac
# absolute value and square root of complex numbers with the last digits of the C library glibc 2.43, on systems with an older one
W="$(mktemp -d)"; trap 'rm -rf "$W"' EXIT
if command -v cc > /dev/null && cc -O2 -march=x86-64 -mtune=generic -ffp-contract=off -fPIC -shared -o "$W/same_digits.so" "$D/program/same_digits_v2.c" -lm; then L="$W/same_digits.so"; else L=; fi
LD_PRELOAD="$L" "$P" -B "$D/program/$S" "$@"
