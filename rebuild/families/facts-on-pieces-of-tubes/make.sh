#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE into the folder OUT, under its module path
# bash make.sh all OUT      writes all files
# A file with long numbers takes them from texts of other folders, which have to stand below OUT first (INPUTS.tsv, names/needs.tsv.zst).
set -eu
H=$(cd "$(dirname "$0")" && pwd)
python3 -I -B "$H/program/write.py" "$1" "$2"
