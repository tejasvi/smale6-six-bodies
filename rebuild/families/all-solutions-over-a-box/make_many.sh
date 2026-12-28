#!/bin/bash
# bash make_many.sh NAMES OUT [JOBS]   writes the Lean text of every module that is named in the file NAMES (one a line) into the folder OUT; each cell is made once,
# JOBS cells at a time (default: one a processor, as far as the memory goes); files that are there already stay, so a run that was cut goes on where it stopped
set -eu
python3 -B "$(dirname "$0")/program/make_cell.py" "list:$1" "$2" ${3:+--jobs "$3"}
