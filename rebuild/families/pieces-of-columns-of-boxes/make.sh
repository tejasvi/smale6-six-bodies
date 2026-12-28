#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE to OUT/<its path>.lean      (MODULE = all:<beginning of names> for many at once)
# bash make.sh --list          the names of all modules
# needs python3 (3.8 or later, PYTHON=<another python>) with its standard library, nothing else
set -eu; H=$(cd "$(dirname "$0")" && pwd); [ "$1" = --list ] && exec "${PYTHON:-python3}" -I -B "$H/program/make.py" --list
mkdir -p "$2"; exec "${PYTHON:-python3}" -I -B "$H/program/make.py" "$2" "$1"
