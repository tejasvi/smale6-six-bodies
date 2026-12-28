#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<path of the module>.lean       make.sh all OUT LANES : all texts       make.sh list FILE OUT LANES : those named in FILE
# The compiled helper (program/twin.c, needs a C compiler and GMP) is built once at OUT/twin.so; without it plain Python writes the same texts, about 150 times slower. TW_LIB=/path/twin.so takes one that exists.
set -u; H=$(cd "$(dirname "$0")" && pwd); O=$2; [ "$1" = list ] && O=$3; mkdir -p "$O" || exit 1; O=$(cd "$O" && pwd)
if [ -z "${TW_LIB:-}" ]; then T=$O/twin.so; if [ ! -s "$T" ]; then cc -O2 -fPIC -shared -o "$T.$$" "$H/program/twin.c" -lgmp 2> /dev/null && mv "$T.$$" "$T" || echo "no C compiler or no GMP: plain Python, slow" >&2; fi; [ -s "$T" ] && export TW_LIB=$T; fi
if [ "$1" = list ]; then F=$(readlink -f "$2"); exec python3 -I -B "$H/program/make_texts.py" list "$F" "$O" "${4:-1}"; elif [ "$1" = all ]; then exec python3 -I -B "$H/program/make_texts.py" all "$O" "${3:-1}"; else exec python3 -I -B "$H/program/make_texts.py" "$1" "$O"; fi
