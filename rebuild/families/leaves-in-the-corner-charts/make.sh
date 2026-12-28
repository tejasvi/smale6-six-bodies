#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<path of the module>.lean ; PYTHON=<another python> for the records, which need numpy (README.md)
exec "${PYTHON:-python3}" -I -B "$(dirname "${BASH_SOURCE[0]}")/program/make.py" "$1" "$2"
