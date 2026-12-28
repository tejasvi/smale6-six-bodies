#!/bin/bash
# bash make.sh MODULE OUT: writes the Lean text of MODULE (ZF4.<box>.<file>) to OUT/<its path>.lean, together with all other files of the same box.  A box that is there already is not written again.
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu; cd "$(dirname "$0")"; m=$1; o=$2; b=${m#ZF4.}; b=${b%%.*}; f=$o/$(tr . / <<< "$m").lean
[ -s "data/$b.txt.xz" ] || { echo "no box $b in this folder" >&2; exit 1; }
[ -s "$f" ] || python3 -B program/write_box.py data "$o" "$b"
[ -s "$f" ] || { echo "the box $b has no file $m" >&2; exit 1; }
