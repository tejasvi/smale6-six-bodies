#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<MODULE>.lean
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mkdir -p "$2"
"${PYTHON:-python3}" -I -B "$here/program/write_one.py" "$1" "$2/.$1.new$$" > /dev/null
mv -f "$2/.$1.new$$" "$2/$1.lean"
