#!/bin/bash
# bash make.sh MODULE OUT : writes OUT/<path of MODULE>.lean (README.md)
exec "${PYTHON:-python3}" -B "$(dirname "$0")/program/make_piece.py" "$1" "$2"
