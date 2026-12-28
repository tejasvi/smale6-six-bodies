#!/bin/bash
# bash make.sh MODULE OUT    the Lean text of MODULE (EQCZ.<..>) then stands at OUT/EQCZ/<..>.lean
set -eu -o pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mkdir -p "$2"
case "$1" in
  EQCZ.CCert.*) LANES=1 exec "${PYTHON:-python3}" -B "$HERE/program/make_batch.py" "$HERE/data" "$1" "$2" ;;
  EQCZ.*) f="${1//.//}.lean"; [ -s "$2/$f" ] || zstd -dcq --long=27 "$HERE/data/trees_as_texts.tar.zst" | tar -xf - -C "$2" "$f"; [ -s "$2/$f" ] ;;
  *) echo "no module of this folder: $1" >&2; exit 1 ;;
esac
