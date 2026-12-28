#!/bin/bash
# bash make.sh MODULE OUT    the Lean text of MODULE (CLEBW<..>) then stands at OUT/CLEBW<..>/<..>.lean
set -eu -o pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mkdir -p "$2"
exec "${PYTHON:-python3}" -B "$HERE/program/write_texts.py" "$1" "$2"
