#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<MODULE>.lean. Needs python3, nothing else; reads only this folder.
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec "${PYTHON:-python3}" -I -B "$here/program/print_texts.py" "$1" "$2"
