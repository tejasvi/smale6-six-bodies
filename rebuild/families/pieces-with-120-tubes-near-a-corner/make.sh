#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE below OUT. Reads only this folder. Needs zstd, a C compiler, and python3 with numpy, mpmath, python-flint.
# The record files (..RecV1) take 3 to 10 minutes with 8 processes (LANES=..), the others no time.
set -eu -o pipefail
H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); M=$1; mkdir -p "$2"; O=$(cd "$2" && pwd); W=$(mktemp -d "$O/.part.XXXXXX")
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
case $M in
  MMCT1P.CW_r2_51o64_3o8_1o128R1RecV1|MMCT1P.CW_r3_23o32_1o4_3o64R1RecV1)       # two record files are given as texts, see README.md
    zstd -dcq --long=27 "$H/data/two_record_files.tar.zst" | tar -xf - -C "$W" "${M//.//}.lean";;
  *) "${PYTHON:-python3}" -I -B "$H/program/make_certificates.py" "$M" "$W" "${LANES:-8}";;
esac
[ -s "$W/${M//.//}.lean" ] || { echo "nothing written for $M" >&2; exit 2; }
# every text is finished before it goes to its place, in one step, so that several calls may write into the same OUT
(cd "$W" && find . -type f -print0) | while IFS= read -r -d '' f; do mkdir -p "$O/$(dirname "$f")"; mv -f "$W/$f" "$O/$f"; done
find "$W" -depth -type d -exec rmdir {} +
