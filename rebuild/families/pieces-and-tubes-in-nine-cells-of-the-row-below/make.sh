#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean ; MODULE without its last part (SlotA1.F5C42.T38i0j0, SlotA1.K4C42.T38b00ppp): all files of that base or tree
set -eu
here=$(cd "$(dirname "$0")" && pwd)
"${PYTHON:-python3}" -B "$here/program/texts.py" "$1" "$2"
