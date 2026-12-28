#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE, and with it all files of the same box, to OUT
set -eu
D=$(cd "$(dirname "$0")" && pwd); M=$1; O=$2; mkdir -p "$O"
[ -s "$O/$M.lean" ] && exit 0
B=${M#H2E3O_}; B=${B%_s[0-9][0-9][0-9]}
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
# abs and the square root of complex numbers have other last digits in other versions of the C library; program/same_digits.c gives those of glibc 2.43 under every version
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
if "${CC:-cc}" -O2 -march=x86-64 -mtune=generic -ffp-contract=off -fPIC -shared -o "$W/same_digits.so" "$D/program/same_digits.c" -lm 2> "$W/cc.log"; then export LD_PRELOAD="$W/same_digits.so"
else echo "no C compiler here: with a C library other than glibc 2.43 the last digits, and the sums, will be others" >&2; fi
python3 -I -B "$D/program/write_texts.py" "$D/data/boxes.tsv" "$O" "$B"
[ -s "$O/$M.lean" ]
