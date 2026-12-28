#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of the module GCPL.<name> to OUT/GCPL/<name>.lean
set -eu; out=$(realpath -m "$2"); cd "$(dirname "$0")"; exec python3 -B program/make_certificates.py . "$out" "$1"
