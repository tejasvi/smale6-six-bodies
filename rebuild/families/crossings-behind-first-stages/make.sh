#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
f="$2/$(printf '%s' "$1" | tr . /).lean"
mkdir -p "$(dirname "$f")"
"${PYTHON:-python3}" -I -B "$here/program/write_one.py" "$1" "$f.new$$" > /dev/null
mv -f "$f.new$$" "$f"
