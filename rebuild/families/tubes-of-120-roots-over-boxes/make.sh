#!/bin/bash
# make.sh MODULE OUT: writes the Lean text of MODULE, and the other texts of the same piece, below OUT. Reads only this folder.
# Needs zstd and, for the pieces, Python 3 with numpy (python3 in the PATH, or PYTHON=/path/to/python); LANES = processes at a time (up to 8 by itself).
set -eu -o pipefail
H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); M=$1; mkdir -p "$2"; O=$(cd "$2" && pwd); export PYTHONDONTWRITEBYTECODE=1
W=$(mktemp -d "$O/.part.XXXXXX"); trap 'rm -rf "$W"' EXIT; mkdir "$W/texts" "$W/steps"
case $M in
  NPAL1.RR*|NPAL1.RTR*) T=${M//.//}.lean; mkdir -p "$W/texts/$(dirname "$T")"; zstd -dcq --long=27 "$H/data/owners.tar.zst" | tar -xOf - "$T" > "$W/texts/$T";;
  *) for c in cc gcc clang; do       # with a C compiler the small linear steps are compiled; without one Python takes the same steps, slower
       if [ ! -s "$W/steps/small_steps.so" ] && command -v $c > /dev/null; then $c -O3 -march=x86-64-v3 -ffp-contract=off -shared -fPIC -o "$W/steps/small_steps.so" "$H/program/small_steps.c" -lm 2> /dev/null || rm -f "$W/steps/small_steps.so"; fi
     done
     KERNEL_DIR="${KERNEL_DIR:-$W/steps}" "${PYTHON:-python3}" "$H/program/make_piece.py" "$M" "$W/texts";;
esac
[ -s "$W/texts/${M//.//}.lean" ] || { echo "nothing written for $M" >&2; exit 2; }
# every text is finished before it goes to its place, in one step, so that several calls may write into the same OUT
(cd "$W/texts" && find . -type f -print0) | while IFS= read -r -d '' f; do mkdir -p "$O/$(dirname "$f")"; mv -f "$W/texts/$f" "$O/$f"; done
