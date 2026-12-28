#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE is written to OUT/<its path>.lean and held against its SHA-256.
# make.sh all OUT [LANES] [PATTERN] : every text (or those whose names fit the regular expression PATTERN).      make.sh check LANES : all of them in memory, only compared.
# Needs python3 (3.9 or newer, standard library only); reads only this folder and writes nothing into it.
set -eu; export LC_ALL=C.UTF-8; cd "$(dirname "$0")"
[ "$1" = check ] && exec python3 -B program/make_text.py check data "${2:-4}"
case "$2" in /*) O=$2;; *) O=$OLDPWD/$2;; esac; mkdir -p "$O"
if [ "$1" = all ]; then exec python3 -B program/make_text.py all data "$O" "${3:-4}" "${4:-}"; else exec python3 -B program/make_text.py one data "$O" "$1"; fi
