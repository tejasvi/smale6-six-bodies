#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean texts of the group of tubes that holds MODULE below the folder OUT
# LANES=8 bash make.sh ..  searches eight certificates side by side; the texts are the same
set -eu
python3 -I -c 'import numpy, flint' 2> /dev/null || { echo "make.sh needs Python 3 with numpy and python-flint" >&2; exit 2; }
command -v zstd > /dev/null || { echo "make.sh needs the program zstd" >&2; exit 2; }
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; W=$(cd "$2" && mktemp -d "$PWD/digits.XXXXXX")
case "$W" in *[[:space:]:]*) rmdir "$W"; W=$(mktemp -d);; esac; trap 'rm -rf "$W"' EXIT      # LD_PRELOAD cuts a path at a space
. "$H/program/digits.sh"                     # the same last digits with every C library
v=$(python3 -I -c 'import numpy; print(numpy.__version__)'); [ "$v" = 2.5.3 ] || say "numpy is version $v here, our files were made with 2.5.3"
python3 -I -B "$H/program/make_group.py" "$1" "$2"
late
