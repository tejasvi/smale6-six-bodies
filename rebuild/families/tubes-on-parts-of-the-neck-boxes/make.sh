#!/bin/bash
# bash make.sh MODULE OUT      the Lean text of MODULE, written to OUT/<its path>.lean
# Needs a C compiler (gcc, or CC=..), zstd and python3 (or PYTHON=..), no other package. The same bytes on every processor.
set -eu; H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
"${CC:-gcc}" -O3 -march=native -ffp-contract=off -Wno-psabi -shared -fPIC -o "$T/numbers.so" "$H/program/newton.c" "$H/program/fit.c" -lm
"${PYTHON:-python3}" -B "$H/program/write_text.py" "$T/numbers.so" "$O" "$1"
