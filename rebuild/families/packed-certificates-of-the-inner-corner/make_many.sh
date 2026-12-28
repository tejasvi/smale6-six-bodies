#!/bin/bash
# bash make_many.sh NAMES OUT    NAMES: a file with one module a line; LANES=<n> certificates files at a time (else one a processor)
set -eu -o pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mkdir -p "$2"; D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
awk -v d="$D" '/^EQCZ\./ {print $1 > (d ($1 ~ /^EQCZ\.CCert\./ ? "/computed" : "/stored"))}' "$1"
if [ -s "$D/stored" ]; then
  sed 's,\.,/,g; s,$,.lean,' "$D/stored" > "$D/members"
  zstd -dcq --long=27 "$HERE/data/trees_as_texts.tar.zst" | tar -xf - -C "$2" -T "$D/members"
fi
if [ -s "$D/computed" ]; then "${PYTHON:-python3}" -B "$HERE/program/make_batch.py" "$HERE/data" "@$D/computed" "$2"; fi
