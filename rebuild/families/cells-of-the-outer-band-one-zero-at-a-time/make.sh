#!/bin/bash
# bash make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean      (MODULE = all:<beginning of names> for many at once)
# needs: python3 with its standard library (PYTHON=<another python>) and a C compiler (cc, or CC=...); any processor
set -eu; H=$(cd "$(dirname "$0")" && pwd); M=$1; O=$2; mkdir -p "$O"; T=$(mktemp -d); trap 'rm -r "$T"' EXIT
for c in kernel numbers; do                    # the processor's own instructions if the compiler knows them: speed, not digits
  ${CC:-cc} -O3 -ffp-contract=off -march=native -shared -fPIC -o "$T/$c.so" "$H/program/$c.c" -lm 2> /dev/null ||
  ${CC:-cc} -O3 -ffp-contract=off -shared -fPIC -o "$T/$c.so" "$H/program/$c.c" -lm
done
"${PYTHON:-python3}" -B "$H/program/band.py" "$T/kernel.so" "$T/numbers.so" "$H/data" "$O" "$M"
