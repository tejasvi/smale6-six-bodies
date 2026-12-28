#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE at OUT/<its path>.lean
# bash make.sh all OUT LANES   writes all of them
# needs python 3.13 or later (3.9 and later work too, slower); a C compiler makes it a hundred times faster (README.md)
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
cd "$(dirname "$0")" || exit 1
if [ "$1" = all ]; then exec python3 -B program/leaves.py all "$(realpath -m "$2")" "${3:-4}"; else exec python3 -B program/leaves.py one "$1" "$(realpath -m "$2")"; fi
