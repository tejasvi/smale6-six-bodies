#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean texts of the leaf that MODULE belongs to below OUT (all files of a leaf come out of one run).
# PYTHON = a python 3 with numpy and python-flint (default python3); PROCESSES = how many processes the records may use (default 4).
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu; H=$(cd "$(dirname "$0")" && pwd); O=$(mkdir -p "$2" && cd "$2" && pwd); exec "${PYTHON:-python3}" -B "$H/program/make_leaf.py" "$1" "$O"
