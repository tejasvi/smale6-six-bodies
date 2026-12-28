#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE is written to OUT/<its path>.lean and held against its SHA-256.   make.sh all OUT [LANES] [PATTERN] : every text of the tables (or those whose names fit PATTERN).
# Needs gcc and g++ (C++20, 128-bit integers), python3 (3.9 or newer, standard library only) and xz; reads only this folder.  The compiled reader is kept in work/ (or in OUT/.work, when this folder can not be written).
set -eu; export LC_ALL=C.UTF-8; cd "$(dirname "$0")"; M=$1; case "$2" in /*) O=$2;; *) O=$OLDPWD/$2;; esac; mkdir -p "$O"; W=work; mkdir -p work 2>/dev/null && [ -w work ] || { W=$O/.work; mkdir -p "$W"; }
T=texts/${M//.//}.lean; if [ -f "$T" ]; then mkdir -p "$O/$(dirname "${M//.//}")"; cp "$T" "$O/${M//.//}.lean"; echo "$M text"; exit 0; fi      # a text that lies here as it is
build() {      # -ffp-contract=off: the last digits hang on it; -march=native: speed only
  ${CC:-gcc} -O2 $1 -ffp-contract=off -c -o "$W/order.$$.o" program/double_order.c && ${CXX:-g++} -std=c++20 -O2 $1 -ffp-contract=off -pthread -o "$W/codec.$$" program/codec.cpp "$W/order.$$.o" && mv "$W/codec.$$" "$W/codec" && rm -f "$W/order.$$.o"; }
[ -x "$W/codec" ] || build -march=native 2> /dev/null || build ""
[ -s "$W/heads.txt" ] || { xz -dc data/heads.txt.xz > "$W/heads.$$" && mv "$W/heads.$$" "$W/heads.txt"; }
if [ "$M" = all ]; then exec python3 -B program/tables.py all data "$W/codec" "$W/heads.txt" "$O" "${3:-4}" "${4:-}"; else exec python3 -B program/tables.py one data "$W/codec" "$W/heads.txt" "$O" "$M"; fi
