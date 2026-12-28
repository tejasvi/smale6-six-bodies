#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE, written to OUT/<path of the module>.lean (needs gcc, zstd, python3 and a processor with fused multiply-add)
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu; cd "$(dirname "$0")"
[ -x program/numbers ] || { gcc -O3 -march=x86-64-v3 -ffp-contract=off -w program/numbers.c -o program/numbers.$$ -lm; mv -f program/numbers.$$ program/numbers; }
exec python3 -I -B program/print_texts.py "$@"
