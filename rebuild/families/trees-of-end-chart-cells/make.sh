#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE, and all other texts of the same tree, below OUT. Needs python3 with numpy 2.5.3 (PYTHON names another one), a C compiler and awk.
# The small C part is compiled at every call; to do that once for many trees:  cc -O3 -march=x86-64-v3 -ffp-contract=off -fcx-limited-range -shared -fPIC -o /some/place/pk2k_v3.so program/pk2k_v3.c -lm; export KERNEL_SO=/some/place/pk2k_v3.so
set -eu
D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$2"; O=$(cd "$2" && pwd); T=$(mktemp -d); trap 'rm -r "$T"' EXIT
if [ -z "${KERNEL_SO:-}" ]; then ${CC:-cc} -O3 -march=x86-64-v3 -ffp-contract=off -fcx-limited-range -shared -fPIC -o "$T/pk2k_v3.so" "$D/program/pk2k_v3.c" -lm; export KERNEL_SO="$T/pk2k_v3.so"; fi
mkdir "$T/w"; PYTHONDONTWRITEBYTECODE=1 "${PYTHON:-python3}" -B "$D/program/tree.py" "$1" "$O" "$T/w"
