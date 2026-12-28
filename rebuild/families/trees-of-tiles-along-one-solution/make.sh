#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE below the folder OUT; ends with code 3 and a sentence if it is not the published text
set -eu
exec python3 -I -B "$(dirname "$0")/program/make_tiles.py" "$1" "$2"
