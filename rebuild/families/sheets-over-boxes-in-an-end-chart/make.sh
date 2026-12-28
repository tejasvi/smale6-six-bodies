#!/bin/bash
# bash make.sh MODULE OUT    the Lean text of MODULE (C147DBE1.L..) then stands below OUT, points in the name are folders
# PYTHON=<program>           a Python with numpy 2.5 (else python3); it is needed for the files T, U and P, the others are stored
set -eu
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
if [[ $1 =~ ^C147DBE1\.L[abes]?[0-9]+\.[TUP][0-9]+$ ]]; then exec "${PYTHON:-python3}" -B "$HERE/program/write_texts.py" "$1" "$2"; fi
f="${1//.//}.lean"; mkdir -p "$2"
zstd -dcq --long=28 "$HERE/data/sheets_as_texts.tar.zst" | tar -xf - -C "$2" "$f"
