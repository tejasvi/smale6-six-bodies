#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean ; MODULE without its last part (FAH1.F5C52.T47i0j0): all files of that base
set -eu
here=$(cd "$(dirname "$0")" && pwd)
"${PYTHON:-python3}" -B "$here/program/texts.py" "$1" "$2"
