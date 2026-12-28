#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE under OUT, and with it the other seven texts of the same box
# With a C compiler the integer kernels of program/kernels are compiled first (a box then takes one to two minutes, without them many times longer; the numbers are the same), and
# program/same_digits.c is laid in front of the C library: hypot, and abs and sqrt of complex numbers, then give the last digits of a C library built for processors with fused multiply-add (ours: glibc 2.43 for x86-64-v3) on every system. Without a compiler, and with
# a C library that rounds otherwise, it stops with code 3.
set -eu
OUT=$(realpath -m "$2"); H=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT; mkdir -p "$OUT"
PY=${PYTHON:-python3}; C=""
for c in cc gcc clang; do   # the first compiler that works
  if [ -z "$C" ] && command -v $c > /dev/null && $c -O2 -march=x86-64 -mtune=generic -ffp-contract=off -fPIC -shared -o "$W/same_digits.so" "$H/program/same_digits.c" -lm 2> "$W/why"; then C=$c; fi
done
if [ -n "$C" ]; then
  $C -O3 -march=x86-64-v3 -shared -fPIC -o "$W/tm4k_v2.so" "$H/program/kernels/tm4k_v2.c"; $C -O3 -march=x86-64-v3 -shared -fPIC -o "$W/cb_tm2k_v1.so" "$H/program/kernels/cb_tm2k_v1.c"
  $C -O3 -march=x86-64-v3 -ffp-contract=off -shared -fPIC -o "$W/small_steps.so" "$H/program/kernels/small_steps.c" -lm
fi
if [ -n "$C" ]; then export LD_PRELOAD="$W/same_digits.so"
elif [ "$("$PY" -c 'print(abs(17+27j).hex())')" != 0x1.fe7f6f939a553p+4 ] && [ "${OTHER_DIGITS:-no}" != yes ]; then
  echo "make.sh: no C compiler that works (cc, gcc or clang) and a C library that rounds the length of a complex number otherwise than ours: the text would get other last digits than the published sums. Install a compiler, or say OTHER_DIGITS=yes to write it all the same." >&2; [ ! -s "$W/why" ] || cat "$W/why" >&2; exit 3
fi
KERNELS="${KERNELS:-$W}" "$PY" -B "$H/program/make_text.py" "$1" "$OUT"
