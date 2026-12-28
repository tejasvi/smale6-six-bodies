#!/bin/bash
# bash make.sh MODULE OUT : writes OUT/<path of the module>.lean.  Needs python 3.13 or later with numpy and mpmath, and a processor with AVX2.
set -eu; H=$(cd "$(dirname "$0")" && pwd); P=${PYTHON:-python3}; exec "$P" -B "$H/program/make_text.py" "$1" "$2"
