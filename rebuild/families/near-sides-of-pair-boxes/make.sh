#!/bin/bash
# bash make.sh MODULE OUT        the Lean text of MODULE, written to OUT/<its path>.lean
# Needs python3 (or PYTHON=..) with numpy, a C compiler (cc, or CC=..) for the first call, and a processor with AVX2 and fused multiply-add.
set -eu
mkdir -p "$2"
exec "${PYTHON:-python3}" -B "$(cd "$(dirname "$0")" && pwd)/program/make_files.py" "$(cd "$2" && pwd)" "$1"
