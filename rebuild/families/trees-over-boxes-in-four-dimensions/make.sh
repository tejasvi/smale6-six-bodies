#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE into the folder OUT
# bash make.sh all OUT      writes all files
set -eu
H=$(cd "$(dirname "$0")" && pwd)
python3 -I -B "$H/program/make_family.py" "$1" "$2"
