#!/bin/bash
# bash make.sh MODULE OUT      writes the Lean text of MODULE at OUT/<its path>.lean; the leaf files that it imports have to stand in OUT (INPUTS.tsv)
# bash make.sh all OUT LANES   writes all of them
# needs python 3.9 or later with numpy, 2.5.3 on a processor with AVX-512 (README.md)
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
cd "$(dirname "$0")" || exit 1
if [ "$1" = all ]; then exec python3 -B program/kills.py all "$(realpath -m "$2")" "${3:-4}"; else exec python3 -B program/kills.py one "$1" "$(realpath -m "$2")"; fi
