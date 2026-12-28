#!/bin/bash
# bash make_many.sh NAMES OUT    NAMES: a file with one module a line; LANES=<n> processes side by side (else one a processor); PYTHON as in make.sh
set -eu -o pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mkdir -p "$2"; D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
awk -v d="$D" '{print $1 > (d ($1 ~ /^C147DBE1\.L[abes]?[0-9]+\.[TUP][0-9]+$/ ? "/computed" : "/stored"))}' "$1"
if [ -s "$D/stored" ]; then
  sed 's,\.,/,g; s,$,.lean,' "$D/stored" > "$D/members"
  zstd -dcq --long=28 "$HERE/data/sheets_as_texts.tar.zst" | tar -xf - -C "$2" -T "$D/members"
fi
if [ -s "$D/computed" ]; then "${PYTHON:-python3}" -B "$HERE/program/write_texts.py" --many "$D/computed" "$2"; fi
