#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean      (MODULE = all:<beginning of names> for many at once)
# bash make.sh --list          the names of all modules
# needs python3 with its standard library (PYTHON=<another python>) and a C compiler (cc, or CC=...); any processor
set -eu; H=$(cd "$(dirname "$0")" && pwd); [ "$1" = --list ] && exec "${PYTHON:-python3}" -I -B "$H/program/make.py" --list
M=$1; O=$2; mkdir -p "$O"; T=$(mktemp -d); trap 'rm -r "$T"' EXIT; S=(-O3 -ffp-contract=off -shared -fPIC -o "$T/n.so" "$H/program/numbers.c" -lm)
${CC:-cc} -march=native "${S[@]}" 2> "$T/log" || ${CC:-cc} "${S[@]}"          # the processor's own instructions if the compiler knows them: speed, not digits
"${PYTHON:-python3}" -I -B "$H/program/make.py" "$T/n.so" "$O" "$M"
