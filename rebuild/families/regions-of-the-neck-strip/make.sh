#!/bin/bash
# bash make.sh MODULE OUT: writes the region that MODULE belongs to below OUT (all its files).  bash make.sh all OUT LANES: all regions, LANES of them side by side.
# The texts of the leaves of the region have to stand below OUT before, or below the folder that the variable TEXTS names; README.md says which they are.
O=$(realpath -m "$2") && cd "$(dirname "$0")" && exec "${PYTHON:-python3}" -B program/print_texts.py "$1" "$O" ${3:-}
