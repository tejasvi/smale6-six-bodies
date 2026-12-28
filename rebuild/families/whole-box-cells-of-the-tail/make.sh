#!/bin/bash
# bash make.sh MODULE OUT     writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh @LIST OUT      every module of the file LIST (one name a line)
# needs python3 (standard library) and a C++ compiler (g++, or the one named in CXX)
set -eu
case "$1" in @*) list=$(readlink -f "${1#@}") ;; *) list= ;; esac
mkdir -p "$2"
out=$(readlink -f "$2")
cd "$(dirname "$(readlink -f "$0")")"
if [ -n "$list" ]; then exec python3 -B program/cells.py --list "$list" "$out"; else exec python3 -B program/cells.py "$1" "$out"; fi
