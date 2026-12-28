#!/bin/bash
# bash make.sh MODULE OUT    the text of MODULE (and of all other files of its box) then stands below OUT/HE5W/
set -eu
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec "${PYTHON:-python3}" -I -B "$HERE/program/one_box.py" "$HERE/data/boxes.jsonl" "$1" "$2"
