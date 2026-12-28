#!/bin/bash
# make.sh MODULE OUT : writes the Lean text of one module of this folder to OUT/<path>.lean
# make.sh ALL OUT JOBS : writes all of them, JOBS sides at a time. PYTHON names the Python that has numpy (default python3), CC the C compiler (default gcc).
set -eu
H=$(cd "$(dirname "$0")" && pwd)
for k in pk2k_v1 dpk_v1 product fixed_solve equations; do
  if [ ! -e "$H/program/$k.so" ]; then
    t="$H/program/.$k.$$.so"          # a name of its own, then renamed: several first calls side by side do no harm
    "${CC:-gcc}" -O3 -march=x86-64-v3 -ffp-contract=off -shared -fPIC -o "$t" "$H/program/$k.c" -lm
    mv -f "$t" "$H/program/$k.so"
  fi
done
exec "${PYTHON:-python3}" -B "$H/program/write_sides.py" "$@"
