#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/<its path>.lean
# bash make.sh all OUT [LANES]     writes all 104,520 texts (some 13 GB)
# It compiles program/enclose.c first (gcc and GMP), into a folder of its own that goes away again. ENCLOSE=/path/of/the/compiled/program skips that.
set -e
D=$(cd "$(dirname "$0")" && pwd)
if [ -z "$ENCLOSE" ]; then
  T=$(mktemp -d); trap 'rm -r "$T"' EXIT; ENCLOSE=$T/enclose
  gcc -O2 -o "$ENCLOSE" "$D/program/enclose.c" -lgmp 2> "$T/err" || { echo "program/enclose.c could not be compiled: it needs gcc and GMP (Debian, Ubuntu: gcc, libgmp-dev)" >&2; head -n 5 "$T/err" >&2; exit 3; }
fi
python3 -I -B "$D/program/print_texts.py" "$ENCLOSE" "$D/data" "$@"
