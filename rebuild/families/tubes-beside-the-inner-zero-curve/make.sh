#!/bin/bash
# make.sh MODULE OUT | --all OUT | --list : see program/make.py
cd "$(dirname "${BASH_SOURCE[0]}")" || exit 2
out=${2-}; case "$out" in ''|/*) ;; *) out=$OLDPWD/$out ;; esac
exec python3 -B program/make.py "$1" ${out:+"$out"}
