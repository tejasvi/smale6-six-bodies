#!/bin/bash
# bash make_many.sh NAMES OUT    NAMES: a file with one module a line; LANES=<n> cells at a time (else one a processor); PYTHON and NEWTON_LIB as in make.sh
set -eu -o pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mkdir -p "$2"
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
sed -n 's/^\(MmInt1\.EndData_m24m13_1_c0\(_[a-z0-9]*\)\{0,1\}\)\([[:space:]].*\)\{0,1\}$/\1/p' "$1" | sort -u | sed 's,\.,/,g; s,$,.lean,' > "$D/stored.txt"
[ ! -s "$D/stored.txt" ] || zstd -dcq --long=27 "$HERE/data/one_cell_as_texts.tar.zst" | tar -xf - -C "$2" -T "$D/stored.txt"
grep '^MmInt1\.EndData_' "$1" | grep -v '^MmInt1\.EndData_m24m13_1_c0\(_\|[[:space:]]\|$\)' > "$D/names.txt" || true
[ ! -s "$D/names.txt" ] || bash "$HERE/make.sh" "@$D/names.txt" "$2"
