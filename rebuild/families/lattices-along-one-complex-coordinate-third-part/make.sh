#!/bin/bash
# bash make.sh MODULE OUT              writes the Lean text of MODULE to OUT/<path of the module>.lean
# bash make.sh --lattice NAME OUT      all files of one lattice (NAME as in the table);    bash make.sh --all OUT [PROCESSES]   all files
# Needs a C compiler (CC=... names one) and Python 3.8 or newer (PYTHON=... names one), no package.  program/numbers.c is compiled at the first call, into the
# temporary directory (TMPDIR); NUMBERS=/path/numbers.so uses a compiled one.
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu -o pipefail
case ${1:-} in --all) o=2;; --lattice) o=3;; ?*) o=2;; *) o=9;; esac
if [ $# -lt $o ]; then echo "bash make.sh MODULE OUT, or --lattice NAME OUT, or --all OUT [PROCESSES]" >&2; exit 2; fi
mkdir -p "${!o}"
set -- "${@:1:o-1}" "$(cd "${!o}" && pwd)" "${@:o+1}"
cd "$(dirname "$0")"
export NUMBERS=${NUMBERS:-${TMPDIR:-/tmp}/numbers_$(id -u)_$(cksum < program/numbers.c | tr ' ' _).so}
if [ ! -e "$NUMBERS" ]; then
  "${CC:-cc}" -O2 -ffp-contract=off -shared -fPIC -o "$NUMBERS.$$" program/numbers.c -lm || { echo "the program needs a C compiler; CC=... names one" >&2; exit 2; }
  mv "$NUMBERS.$$" "$NUMBERS"
fi
exec "${PYTHON:-python3}" -I -B program/make_text.py "$@"
