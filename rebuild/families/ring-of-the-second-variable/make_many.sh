#!/bin/bash
# bash make_many.sh NAMES OUT    NAMES: a file with one module a line; all of them are taken out in one pass
set -eu -o pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mkdir -p "$2"
sed -n 's/^HE2W\.\([A-Za-z0-9_]*\).*$/HE2W\/\1.lean/p' "$1" | sort -u > "$2/ring_take.txt"
zstd -dcq --long=27 "$HERE/data/ring_texts.tar.zst" | tar -xf - -C "$2" -T "$2/ring_take.txt"
rm -f "$2/ring_take.txt"
