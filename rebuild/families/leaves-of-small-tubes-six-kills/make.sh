#!/bin/bash
# bash make.sh MODULE OUT: the Lean text of MODULE, and of the whole leaf it belongs to, below OUT. Needs python3 (3.11 or later) with numpy; the variable PYTHON may name another python.
O=$(realpath -m "$2") && cd "$(dirname "$0")" && exec "${PYTHON:-python3}" -B program/make.py "$1" "$O"
