#!/bin/bash
# bash make.sh MODULE OUT            writes the Lean text of MODULE into the folder OUT
# bash make.sh --all OUT PROCESSES   writes all files of data/index.tsv.zst
set -eu
python3 -I -B "$(dirname "$0")/program/make.py" "$@"
