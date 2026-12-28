#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE to OUT/<its path>.lean
# With a C compiler program/same_digits.c and cube_root_glibc.c are laid in front of the C library first: hypot, abs, sqrt and cbrt then give the last digits of a C library built for processors with fused multiply-add (ours: glibc 2.43 for x86-64-v3) on every system.
# Without a compiler, and with a C library that rounds otherwise, it stops with code 3.
set -eu
OUT=$(realpath -m "$2"); H=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
PY=${PYTHON:-python3}; C=""
for c in cc gcc clang; do   # the first compiler that works
  if [ -z "$C" ] && command -v $c > /dev/null && $c -O2 -march=x86-64 -mtune=generic -ffp-contract=off -fPIC -shared -o "$W/same_digits.so" "$H/program/same_digits.c" "$H/program/cube_root_glibc.c" -lm 2> "$W/why"; then C=$c; fi
done
if [ -n "$C" ]; then export LD_PRELOAD="$W/same_digits.so"
elif [ "$("$PY" -c 'print(abs(17+27j).hex())')" != 0x1.fe7f6f939a553p+4 ] && [ "${OTHER_DIGITS:-no}" != yes ]; then
  echo "make.sh: no C compiler that works (cc, gcc or clang) and a C library that rounds the length of a complex number otherwise than ours: the text would get other last digits than the published sums. Install a compiler, or say OTHER_DIGITS=yes to write it all the same." >&2; [ ! -s "$W/why" ] || cat "$W/why" >&2; exit 3
fi
"$PY" -B "$H/program/make_text.py" "$1" "$OUT"
