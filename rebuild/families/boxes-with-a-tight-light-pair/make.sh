#!/bin/bash
# bash make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<path of the module>.lean     (bash make.sh --all OUT LANES: all of them)
# needs python3 (another one: PYTHON=...) with its standard library, and a C compiler (cc, or CC=...); the digits do not depend on the machine
set -eu
D=$(cd "$(dirname "$0")" && pwd)
exec "${PYTHON:-python3}" -I -B "$D/program/make.py" "$@"
