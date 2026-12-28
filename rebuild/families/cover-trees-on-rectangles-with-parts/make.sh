#!/bin/bash
# bash make.sh MODULE OUT    the Lean text of MODULE (H2CMXe3r4_<..>) then stands at OUT/MODULE.lean ; PYTHON=<program> (else python3), nothing but its standard library is used
set -eu
exec "${PYTHON:-python3}" -I -B "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/program/write_text.py" "$1" "$2"
