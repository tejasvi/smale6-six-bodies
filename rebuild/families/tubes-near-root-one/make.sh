#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE, and those of all other files of the same box, below the folder OUT
# bash make.sh MODULE OUT only writes this one file
set -eu
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
exec python3 -I -B "$here/program/make.py" "$here" "$@"
