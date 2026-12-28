#!/bin/bash
# make.sh MODULE OUT | @NAMES OUT | --plain OUT | --all OUT | --list : see program/make.py
cd "$(dirname "${BASH_SOURCE[0]}")" || exit 2
what=$1; case "$what" in @/*) ;; @*) what=@$OLDPWD/${what#@} ;; esac
out=${2-}; case "$out" in ''|/*) ;; *) out=$OLDPWD/$out ;; esac
exec python3 -B program/make.py "$what" ${out:+"$out"}
