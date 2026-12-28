#!/bin/bash
# bash make_many.sh NAMES OUT    NAMES: a file with one module a line; every box that occurs in it is written, LANES boxes at a time (else one a processor)
set -eu
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec "${PYTHON:-python3}" -I -B "$HERE/program/one_box.py" "$HERE/data/boxes.jsonl" "@$1" "$2"
