#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of one module to OUT/<its path>.lean ;  make.sh - OUT < NAMES : the same for a list, one name a line (far quicker for many modules side by side)
# Texts of certificate modules (MixTMCensus..) are looked for in OUT, then in the folder $CERTIFICATES, then in data/certificates (only what the samples need). A text that is missing is named (code 3).
# The program is compiled once into OUT/.exclusions-of-lifts (C++17: g++ or clang++; CXX=... names another one). Needs zstd.
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu; cd "$(dirname "$0")"; m=$1; o=$2; mkdir -p "$o/.exclusions-of-lifts"; p="$o/.exclusions-of-lifts/texts"
if [ ! -x "$p" ] || [ program/texts.cpp -nt "$p" ]; then "${CXX:-g++}" -O2 -std=c++17 -ffp-contract=off -w -o "$p.$$" program/texts.cpp; mv "$p.$$" "$p"; fi
exec "$p" data "$o" "$o:${CERTIFICATES:-data/certificates}:data/certificates" "$m"
