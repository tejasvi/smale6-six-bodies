#!/bin/bash
# make.sh MODULE OUT: writes OUT/<path of MODULE>.lean. Needs python3 with python-flint 0.9.0. The boxes of a curve are made one after the other from its start, so a file far from the start takes longer.
set -eu
H=$(cd "$(dirname "$0")" && pwd)
python3 -c 'import sys, flint; sys.exit(0 if (flint.__version__, flint.__FLINT_VERSION__) == ("0.9.0", "3.6.0") else "python-flint 0.9.0 (FLINT 3.6.0) is needed; this one may give other last digits")'
exec python3 -B "$H/program/make_file.py" "$1" "$2"
