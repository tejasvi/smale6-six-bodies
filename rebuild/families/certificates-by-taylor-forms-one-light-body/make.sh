#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean, with all other texts of its part
set -eu
here=$(cd "$(dirname "$0")" && pwd)
. "$here/program/processor_note_v2.sh"
"${PYTHON:-python3}" "$here/program/make.py" "$1" "$2"
