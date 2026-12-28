#!/bin/bash
# bash make.sh MODULE OUT    takes the text of MODULE (HE2W.<name>) out of data/ring_texts.tar.zst and puts it at OUT/HE2W/<name>.lean
set -eu -o pipefail
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
case "$1" in HE2W.*) f="HE2W/${1#HE2W.}.lean" ;; *) echo "no module of this folder: $1" >&2; exit 1 ;; esac
mkdir -p "$2"
[ -s "$2/$f" ] || zstd -dcq --long=27 "$HERE/data/ring_texts.tar.zst" | tar -xf - -C "$2" "$f"
[ -s "$2/$f" ]
