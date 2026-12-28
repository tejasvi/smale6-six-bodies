#!/bin/bash
# bash make_many.sh NAMES OUT    NAMES: a file with one module a line; LANES=<n> cells at a time (else one a processor); PYTHON as in make.sh
set -eu
exec "${PYTHON:-python3}" -I -B "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/program/write_text.py" --many "$1" "$2"
