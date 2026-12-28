#!/bin/bash
# make.sh MODULE OUT     writes OUT/<path of the module>.lean; MODULE = all writes every text whose certificates are at OUT/FLW494 (make.sh all OUT PART PARTS: one of several equal shares)
set -eu; mkdir -p "$2"; o=$(cd "$2" && pwd); m=$1; shift 2; cd "$(dirname "$0")"; exec python3 -I program/size_checks.py "$m" "$o" "$@"
