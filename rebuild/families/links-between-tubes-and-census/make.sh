#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE below OUT; the text of the tube module that it reads has to stand below OUT already (see README.md)
set -eu
[ "$#" = 2 ] || { sed -n 2p "$0"; exit 1; }
python3 -I -B "$(dirname "$0")/program/links.py" "$1" "$2"
