#!/bin/bash
# make.sh MODULE OUT    takes the Lean text of one file of this cell out of data/texts.tar.zst and lays it at OUT/A/B/C.lean for the module A.B.C
set -eu; H=$(cd "$(dirname "$0")" && pwd); m=${1:?MODULE}; o=${2:?OUT}; f=${m//.//}.lean; mkdir -p "$o"
zstd -dcq --long=27 "$H/data/texts.tar.zst" | tar -C "$o" -xf - --occurrence=1 "$f"
