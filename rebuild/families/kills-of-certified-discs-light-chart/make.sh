#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of the module E1FLK.<name> to OUT/E1FLK/<name>.lean.  It reads the texts GCPL.* that belong to it from OUT/GCPL, or from samples/GCPL, and says which one is missing.
set -eu; out=$(realpath -m "$2"); cd "$(dirname "$0")"; mkdir -p "$out/GCPL"; for f in samples/GCPL/*.lean; do [ -e "$f" ] && [ ! -e "$out/GCPL/$(basename "$f")" ] && cp "$f" "$out/GCPL/"; done
case "$1" in GCPL.*) [ -s "$out/GCPL/${1#GCPL.}.lean" ] && exit 0; echo "the text $1 is written by the folder certified-discs-light-chart"; exit 1;; esac
exec python3 -B program/make_kills.py . "$out" "$1"
