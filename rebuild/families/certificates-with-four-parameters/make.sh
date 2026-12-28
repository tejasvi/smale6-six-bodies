#!/bin/bash
# bash make.sh MODULE OUT      writes OUT/<path of MODULE>.lean. Needs python3 (3.9 or later), nothing else.
set -eu; H=$(dirname "$(readlink -f "$0")"); mkdir -p "$2"; export PYTHONDONTWRITEBYTECODE=1; exec python3 -I -B "$H/program/write.py" "$1" "$2"
