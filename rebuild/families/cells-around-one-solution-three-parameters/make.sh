#!/bin/bash
# bash make.sh MODULE OUT          writes the Lean text of MODULE to OUT/<its path>.lean and compares its SHA-256
# bash make.sh @LIST OUT [LANES]   every module of the file LIST (one name a line)
# bash make.sh all OUT [LANES]     all 35,481 files (36 GB)
# bash make.sh check OUT [LANES]   makes all of them, writes only OUT/made_sums.tsv, compares every sum (check@LIST: only those of LIST)
# needs zstd and python3 with numpy 2.5.3 (its wheel brings OpenBLAS 0.3.34); an x86-64 processor with AVX2 and fused multiply-add (most since 2013 to 2015)
set -eu
case "$1" in @*) what=@$(readlink -f "${1#@}") ;; check@*) what=check@$(readlink -f "${1#check@}") ;; *) what=$1 ;; esac
mkdir -p "$2"
out=$(readlink -f "$2")
cd "$(dirname "$(readlink -f "$0")")"
"${PYTHON:-python3}" -c '
import sys
try: from numpy._core._multiarray_umath import __cpu_features__ as f
except ImportError: from numpy.core._multiarray_umath import __cpu_features__ as f
sys.exit(0 if f.get("AVX2") and f.get("FMA3") else 1)' || { echo "make.sh: this needs numpy and a processor with AVX2 and fused multiply-add; with other last digits Lean refuses some of the files. See README.md" >&2; exit 3; }
exec "${PYTHON:-python3}" -B program/make_texts.py data "$out" "$what" "${3:-1}"
