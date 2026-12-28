#!/bin/bash
# make.sh MODULE OUT : the Lean text of MODULE, written to OUT/<path of the module>.lean     (needs gcc or clang, zstd, python3)
# exit code 3 and one line: this machine computes other last digits than the published text
set -eu
case "${2:-}" in /*|"") ;; *) set -- "$1" "$PWD/$2" ;; esac      # a relative OUT belongs to the caller's directory
cd "$(dirname "$0")"; N=program/numbers
if [ ! -x $N ]; then
  "${CC:-gcc}" -O2 -ffp-contract=off -w $N.c -o $N.$$ -lm || { echo "no C compiler: $N.c has to be compiled first" >&2; exit 2; }
  mv $N.$$ $N; fi
exec python3 -I -B program/print_texts.py "$@"
