#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE below OUT
# bash make.sh --all OUT    writes all texts of this folder
set -eu
[ "$#" = 2 ] || { sed -n 2,3p "$0"; exit 1; }
python3 -I -B "$(dirname "$0")/program/links.py" "$1" "$2"
