#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<path of MODULE>.lean. Needs python3 with numpy, and a C compiler the first time (the library goes to OUT/.build).
set -euo pipefail
H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd)
if [ -z "${PK2K:-}" ]; then
  export PK2K=$O/.build/pk2k_v3.so
  if [ ! -s "$PK2K" ]; then
    mkdir -p "$O/.build"; T=$(mktemp "$O/.build/lib.XXXXXX")
    ${CC:-cc} -O3 -march=x86-64-v3 -ffp-contract=off -fcx-limited-range -shared -fPIC -o "$T" "$H/program/numbers/pk2k_v3.c" -lm
    chmod 755 "$T"; mv -f "$T" "$PK2K"
  fi
fi
exec "${PYTHON:-python3}" -I -B "$H/program/make_cell.py" "$1" "$O"
