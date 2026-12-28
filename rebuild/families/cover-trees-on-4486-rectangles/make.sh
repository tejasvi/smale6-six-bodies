#!/bin/bash
# bash make.sh MODULE OUT    the Lean text of MODULE (P2G..) then stands below OUT, points in the name are folders ; PYTHON=<program> (else python3), nothing but its standard library is used
set -eu
exec "${PYTHON:-python3}" -I -B "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/program/write_text.py" "$1" "$2"
