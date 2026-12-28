#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean; make.sh --all OUT writes all 145,818 texts
# needs Python 3.8 or later (standard library only) and the program zstd; reads only this folder
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu
cd "$(dirname "$0")"
M=${1:?MODULE or --all}; O=${2:?OUT}
case $M in
  --all) python3 -B program/glue.py --table data/records.jsonl.zst --all "$O"; python3 -B program/cells.py --table data/cells.jsonl.zst --all "$O";;
  FC1RPG.*|FC1OBL.*|FC1OCS.*) python3 -B program/glue.py --table data/records.jsonl.zst "$M" "$O";;
  *) python3 -B program/cells.py --table data/cells.jsonl.zst "$M" "$O";;
esac
