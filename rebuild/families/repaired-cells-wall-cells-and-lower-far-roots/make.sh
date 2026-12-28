#!/bin/bash
# bash make.sh MODULE OUT       writes the Lean text of MODULE to OUT/<its path>.lean (one or two seconds)
# bash make.sh --all OUT 16     all texts, 16 processes side by side
# bash make.sh --names          the names of all modules
# needs Python 3.11 or later with numpy: python3 in the PATH, or PYTHON=/path/to/python3 (versions in README.md); a C compiler: cc, or its name in CC
set -eu
here=$(cd "$(dirname "$0")" && pwd)
case "${1:-}" in
  --all) exec "${PYTHON:-python3}" -B "$here/program/write.py" "$2" --all "${3:-4}";;
  --names) exec "${PYTHON:-python3}" -B "$here/program/write.py" --names;;
  ""|-*) sed -n '2,5p' "$0"; exit 1;;
  *) exec "${PYTHON:-python3}" -B "$here/program/write.py" "$2" "$1";;
esac
