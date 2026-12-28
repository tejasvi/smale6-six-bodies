#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE below OUT (python3, standard library only)
set -eu; H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec "${PYTHON:-python3}" -B "$H/program/make_file.py" "$1" "$2"
