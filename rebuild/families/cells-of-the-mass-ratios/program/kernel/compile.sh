#!/bin/bash
# compile.sh LIB : the C parts into the folder LIB, with the python files beside them. cellf_v1.s is what gcc 15.2.0 makes of cellf_v1.c with the options in its head; it is taken so that another compiler does not change the last digits of the fits.
# same_digits.c gives hypot, abs and the square root of complex numbers the last digits of the C library 2.43, with which the files were made; make_cell.py lays it in front of the system's library.
# KERNEL=<folder> takes the ready libraries from there (for a machine without a compiler)
set -eu; H=$(cd "$(dirname "$0")" && pwd); L=$1; CC=${CC:-cc}; cp "$H"/*.py "$H"/*.txt "$L"/
if [ -n "${KERNEL:-}" ]; then cp "$KERNEL"/*.so "$L"/; exit 0; fi
$CC -shared -o "$L/cellf_core_v1.so" "$H/cellf_v1.s" -lm; $CC -O2 -fPIC -shared -o "$L/pk2k_v3.so" "$H/pk2k_v3.c" -lm; $CC -O2 -fPIC -shared -o "$L/centre_kept.so" "$H/centre_kept.c"; $CC -O2 -ffp-contract=off -fPIC -shared -o "$L/same_digits.so" "$H/same_digits.c" -lm
