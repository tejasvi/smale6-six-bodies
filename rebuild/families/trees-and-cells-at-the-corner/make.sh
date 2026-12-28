#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean, and the other files of the same job beside it. Needs a C compiler and python3 with numpy;
# the published bytes come out on every processor, see README.md. Many files at once: PK2K=.. DIGITS=.. python3 program/write_files.py OUT @LIST LANES
set -eu; H=$(cd "$(dirname "$0")" && pwd); M=$1; mkdir -p "$2"; O=$(cd "$2" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; C=${CC:-gcc}
[ -n "${PK2K:-}" ] || { "$C" -O2 -shared -fPIC -o "$T/pk2k.so" "$H/program/kit/pk2k_v1.c"; export PK2K="$T/pk2k.so"; }
# -ffp-contract=off keeps the order of the operations; the processor's own instructions (-march=native) change the speed, not the digits
[ -n "${DIGITS:-}" ] || { K="$H/program/kit"; D="-O3 -ffp-contract=off -shared -fPIC -o $T/digits.so"; "$C" -march=native $D "$K/digits.c" "$K/length.c" -lm 2> "$T/err" || "$C" $D "$K/digits.c" "$K/length.c" -lm; export DIGITS="$T/digits.so"; }
"${PYTHON:-python3}" -B "$H/program/kit/digits.py" || exit 3      # one sentence and code 3 when this compiler does not keep the order
"${PYTHON:-python3}" -B "$H/program/write_files.py" "$O" "$M"
