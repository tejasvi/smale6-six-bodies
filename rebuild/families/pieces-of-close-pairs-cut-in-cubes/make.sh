#!/bin/bash
# bash make.sh MODULE OUT : writes the Lean text of MODULE to OUT/<its path>.lean (Python 3 with numpy 2.5.3 and scipy 1.18.1, an x86-64 processor)
[ $# = 2 ] || { echo "make.sh MODULE OUT" >&2; exit 2; }
D=$(dirname "$(realpath "${BASH_SOURCE[0]}")"); O=$(realpath -m "$2"); f="$O/$(printf %s "$1" | tr . /).lean"
# numpy takes the length of a complex number from the C library, and its versions differ in the last digit: program/same_digits.c gives those of version 2.43 on
# every system.  It is built once for each OUT; LD_PRELOAD that is set already stays as it is.
if [ -z "${LD_PRELOAD:-}" ]; then
  L="$O/.lengths"
  if [ ! -s "$L/same_digits.so" ]; then
    if command -v "${CC:-cc}" > /dev/null; then
      mkdir -p "$L" && "${CC:-cc}" -O2 -march=x86-64-v3 -ffp-contract=off -fPIC -shared -o "$L/$$.so" "$D/program/same_digits.c" -lm && mv "$L/$$.so" "$L/same_digits.so"
    else echo "make.sh: no C compiler (cc, or the one named in CC); with a C library other than 2.43 some files do not come out" >&2; fi
  fi
  [ -s "$L/same_digits.so" ] && export LD_LIBRARY_PATH="$L${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" LD_PRELOAD=same_digits.so
fi
"${PYTHON:-python3}" -I -B "$D/program/write_one.py" "$1" "$f" || exit 1
echo "$f"
