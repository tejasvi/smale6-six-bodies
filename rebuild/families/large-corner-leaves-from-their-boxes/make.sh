#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh all:BEGINNING OUT [PROCESSES]      all modules whose names begin so, for example all:GBQ1E1C.C8.LC.c144_h
# bash make.sh --list          the names of all modules
# needs python3 (3.8 or later, PYTHON=<another python>) with its standard library and gcc (CC=...); any processor
set -eu; H=$(cd "$(dirname "$0")" && pwd); [ "$1" = --list ] && exec "${PYTHON:-python3}" -I -B "$H/program/make.py" --list
M=$1; O=$2; mkdir -p "$O"; T=$(mktemp -d); trap 'rm -r "$T"' EXIT; S=(-O2 -ffp-contract=off -shared -fPIC -o "$T/n.so" "$H/program/numbers.c" -lm)
${CC:-gcc} -march=native "${S[@]}" 2> "$T/log" || ${CC:-gcc} "${S[@]}"      # the processor's own instructions if the compiler knows them: speed, not digits
"${PYTHON:-python3}" -I -B "$H/program/make.py" "$T/n.so" "$O" "$M" "${3:-1}"
