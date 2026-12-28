#!/bin/bash
# make.sh MODULE OUT: writes OUT/MODULE.lean and every other file of the same run.
# Needs python3 with numpy, and `leanc` of Lean 4.35.0 once, to build the check program and a small library (about a minute). To give the published files digit for digit it needs
# a processor with AVX-512: numpy takes other steps for cube roots there. Runs that were made without AVX-512 (last column of data/runs.tsv: d) are made with it switched off.
set -eu
H=$(cd "$(dirname "$0")" && pwd); M=$1; mkdir -p "$2"; O=$(cd "$2" && pwd)
if [ -s "$H/data/texts/$M.lean" ]; then cp "$H/data/texts/$M.lean" "$O/"; exit 0; fi
p=$(awk -F'\t' -v m="$M" 'BEGIN{r=m; sub(/_[0-9][0-9][0-9]$/,"",r)} ($1"")==(m""){a=$7} ($1"")==(r""){b=$7} END{print a!=""?a:b}' "$H/data/runs.tsv")
[ -n "$p" ] || { echo "no run for $M"; exit 1; }
B=${SHEETW_ORACLE_BIN:-$H/program/build/oracle}; D=${SAME_DIGITS_SO:-$H/program/build/same_digits.so}; mkdir -p "$(dirname "$B")" "$(dirname "$D")"
if [ ! -x "$B" ]; then bash "$H/program/build_oracle.sh" "$B.$$" && mv "$B.$$" "$B"; fi
# hypot, cbrt, cpow and the length of a complex number come from the C library, and its versions differ in the last digit: this library stands in front of it (program/digits)
if [ ! -s "$D" ]; then leanc -O2 -ffp-contract=off -fPIC -shared "$H"/program/digits/*.c -lm -o "$D.$$" && mv "$D.$$" "$D"; fi
export LD_PRELOAD="$D${LD_PRELOAD:+:$LD_PRELOAD}" SHEETW_ORACLE_BIN="$B" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
[ "$(python3 -c 'print(abs(17+27j).hex())')" = 0x1.fe7f6f939a553p+4 ] || echo "this Python does not take the library with the fixed last digits: some files may come out with other ones"
wide=$(python3 -c 'from numpy._core._multiarray_umath import __cpu_features__ as f; print(int(bool(f.get("AVX512_SKX"))))')
# the inverse of a small matrix comes from OpenBLAS: its kernels are named, so that they are the same on every processor
if [ "$p" = d ]; then export OPENBLAS_CORETYPE=Haswell OPENBLAS_L2_SIZE=512; [ "$wide" = 0 ] || export NPY_DISABLE_CPU_FEATURES="X86_V4 AVX512_ICL AVX512_SPR"
elif [ "$wide" = 1 ]; then export OPENBLAS_CORETYPE=SkylakeX OPENBLAS_L2_SIZE=1024; fi
python3 -B "$H/program/make_run.py" "$M" "$O"
if [ "$p" = a ] && [ "$wide" = 0 ]; then echo "written, but perhaps with other last digits than the published file: that one was made on a processor with AVX-512"; exit 3; fi
