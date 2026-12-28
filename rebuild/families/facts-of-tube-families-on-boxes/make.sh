#!/bin/bash
# bash make.sh MODULE OUT: the Lean text of MODULE below OUT.   bash make.sh all OUT: all 53,572 texts. Needs python3, nothing else.
O=$(realpath -m "$2") && cd "$(dirname "$0")" && exec python3 -B program/write_short.py "$1" "$O"
