#!/bin/bash
# make_many.sh NAMES OUT JOBS: writes the files named in NAMES (one module a line) and all others of their pairs, every pair once, JOBS searches at a time
set -eu; N=$(readlink -f "$1"); O=$(readlink -m "$2"); cd "$(dirname "$0")"; exec python3 -I program/pairs.py --many "$N" "$O" "${3:-4}"
