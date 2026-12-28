#!/bin/bash
# bash make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean      (MODULE = all:<beginning of names> for many at once)
# needs: python3 with its standard library (PYTHON=<another python>) and a C compiler (cc, or CC=...); any processor
set -eu; H=$(cd "$(dirname "$0")" && pwd); M=$1; O=$2; mkdir -p "$O"; T=$(mktemp -d); trap 'rm -r "$T"' EXIT
${CC:-cc} -O2 -shared -fPIC -o "$T/solution.so" "$H/program/solution.c" -lm
"${PYTHON:-python3}" -B "$H/program/leaf_texts.py" "$T/solution.so" "$H/data" "$O" "$M"
