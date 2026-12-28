#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE into OUT. The texts of the certificate modules that it names have to stand in OUT already (OUT/MixTMCensus<name>.lean).
# RUN_DIR = a working copy that build.sh has made, for many calls; without it one is made and thrown away.
set -eu
PY=${PYTHON:-python3}; $PY -I -c 'import numpy, mpmath, sympy, flint' 2> /dev/null || { echo "make.sh: $PY needs numpy, mpmath, sympy and python-flint (PYTHON=... names another one)" >&2; exit 2; }
mkdir -p "$2"; OUT=$(cd "$2" && pwd); cd "$(dirname "$0")"
if [ -n "${RUN_DIR:-}" ]; then RUN=$RUN_DIR; else RUN=$(mktemp -d); trap 'rm -rf "$RUN"' EXIT; fi
# of several calls at the same time the first one makes the working copy, the others wait for it
if [ ! -e "$RUN/READY" ]; then if mkdir -p "$(dirname "$RUN")" && mkdir "$RUN.making" 2> /dev/null; then bash build.sh "$RUN" >&2; rmdir "$RUN.making"; else for i in $(seq 600); do [ -e "$RUN/READY" ] && break; sleep 1; done; [ -e "$RUN/READY" ] || { echo "make.sh: no working copy in $RUN after 600 seconds" >&2; exit 2; }; fi; fi
$PY -I -B make_one.py "$1" "$OUT" "$RUN"
