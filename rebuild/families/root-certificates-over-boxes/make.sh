#!/bin/bash
# bash make.sh MODULE OUT       writes the Lean text of MODULE to OUT/<its path>.lean (with it the other modules of its part)
# bash make.sh all OUT 32       writes all 2,312 texts with 32 processes
# PYTHON=/path/to/python3 chooses the interpreter; it needs numpy, and python-flint makes it some twenty times faster
# Code 3 at the end: the text is written, but its SHA-256 is not that of the published text (data/sums.xz); the program says so. That happens on processors without AVX-512, see README.md
set -eu
mkdir -p "$2"; out=$(cd "$2" && pwd); cd "$(dirname "$0")"
"${PYTHON:-python3}" -c 'import numpy' 2> /dev/null || { echo "the program needs Python 3 with numpy; PYTHON=... chooses the interpreter" >&2; exit 2; }
# the published texts were made with AVX-512; without it a sentence at the start, and behind the writing the comparison with data/sums.xz
"${PYTHON:-python3}" -c '
import sys
try: from numpy._core._multiarray_umath import __cpu_features__ as f
except ImportError: from numpy.core._multiarray_umath import __cpu_features__ as f
sys.exit(0 if f.get("X86_V4", f.get("AVX512_SKX")) else 1)' || echo "make.sh: this processor has no AVX-512. The published texts were made with it: here many come out with other last digits (another SHA-256). See README.md, Versions" >&2
# the last digits of hypot and abs hang on the C library; program/same_digits.c gives those of glibc 2.43 on every system
W=$(mktemp -d); trap 'rm -r "$W"' EXIT
if command -v "${CC:-cc}" > /dev/null; then "${CC:-cc}" -O2 -ffp-contract=off -fPIC -shared -o "$W/same_digits.so" program/same_digits.c -lm; export LD_PRELOAD="$W/same_digits.so"
  [ "$("${PYTHON:-python3}" -c 'print(abs(17+27j).hex())')" = 0x1.fe7f6f939a553p+4 ] || { echo "program/same_digits.c has no effect here: some last digits would differ from the published texts" >&2; exit 3; }
else echo "no C compiler: with a C library other than glibc 2.43 the last digits of some starting points differ from the published texts" >&2; fi
"${PYTHON:-python3}" -B program/one.py "$1" "$out" ${3:+"$3"}
