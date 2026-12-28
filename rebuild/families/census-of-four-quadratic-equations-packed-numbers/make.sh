#!/bin/bash
# bash make.sh MODULE OUT : writes OUT/<path of the module>.lean.   bash make.sh all OUT LANES : all files, LANES at a time.   bash make.sh names : the names of all modules
# Needs python 3 with numpy and mpmath; the same bytes on every machine.
set -eu; H=$(cd "$(dirname "$0")" && pwd); P=${PYTHON:-python3}; exec "$P" -B "$H/program/make_text.py" "$@"
