#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of one module of the family MF2NS to OUT/MF2NS/<side>/<file>.lean
# needs python3 with numpy (byte for byte: Python 3.14.4, numpy 2.5.3); PYTHON names another interpreter.  With a C compiler and the Python headers a small helper is compiled first: the same numbers, two to three times faster.
# With a C compiler program/same_digits.c is laid in front too: hypot, cabs and csqrt with the last digits of glibc 2.43, also where the library is older.
set -eu; H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); P=${PYTHON:-python3}
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
if cc -O2 -march=x86-64 -mtune=generic -ffp-contract=off -fPIC -shared -o "$T/same_digits.so" "$H/program/same_digits.c" -lm > /dev/null 2>&1; then export LD_PRELOAD="$T/same_digits.so${LD_PRELOAD:+:$LD_PRELOAD}"; fi
if [ -z "${NEAR_FAST+x}" ]; then
  I=$("$P" -c 'import sysconfig; print(sysconfig.get_paths()["include"])')
  if cc -O2 -shared -fPIC -I"$I" -o "$T/xgfast.so" "$H/program/xgfast.c" > /dev/null 2>&1; then export NEAR_FAST="$T/xgfast.so"; else export NEAR_FAST=; fi
fi
"$P" -B "$H/program/write_near.py" "$1" "$2"
