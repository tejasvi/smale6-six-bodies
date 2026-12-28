#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of one module to OUT/<its path>.lean (a test and its kill come together). PYTHON = a python3 with numpy; see README.md
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
cd "$(dirname "${BASH_SOURCE[0]}")" && exec "${PYTHON:-python3}" -B program/make_texts.py "$2" "$1"
