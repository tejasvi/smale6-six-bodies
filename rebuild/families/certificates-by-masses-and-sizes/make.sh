#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE below OUT; the texts of the tubes that it reads have to stand below OUT already (see README.md)
set -eu
[ "$#" = 2 ] || { sed -n 2p "$0"; exit 1; }
python3 -I -B "$(dirname "$0")/program/certificates.py" "$1" "$2"
