#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of the module FCF.Box.<chart>.<name> to OUT (it reads nothing but this folder)
set -eu
python3 -B program/write_tubes.py "$1" "$2"
