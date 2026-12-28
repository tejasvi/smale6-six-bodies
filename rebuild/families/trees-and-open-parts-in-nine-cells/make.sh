#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean ; MODULE without its last part (FAH1.T5C52.T47b20ppp, FAH1.K5H.HT47b20ppp): all files of that tree
set -eu
here=$(cd "$(dirname "$0")" && pwd)
"${PYTHON:-python3}" -B "$here/program/texts.py" "$1" "$2"
