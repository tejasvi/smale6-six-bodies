#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE below the folder OUT
set -eu
python3 -I -B "$(dirname "$0")/program/edges.py" write "$1" "$2"
