#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE below the folder OUT
# bash make.sh "SPS93.*" OUT   all files of one package          bash make.sh all OUT   all files of this folder
set -eu
command -v zstd > /dev/null || { echo "make.sh needs the program zstd" >&2; exit 2; }
exec python3 -I -B "$(dirname "$0")/program/links.py" write "$1" "$2"
