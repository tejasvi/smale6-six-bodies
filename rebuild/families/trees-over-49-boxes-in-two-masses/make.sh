#!/bin/bash
# bash make.sh MODULE OUT            writes the Lean text of MODULE to OUT/<path of the module>.lean
# bash make.sh --box BOX OUT         all files of one box;    bash make.sh --all OUT [PROCESSES]   all files
# Needs a C compiler (CC=... names one), FLINT 3, GMP, zstd and Python 3.8 or newer (PYTHON=... names one).  The C program is compiled at the first call, into the temporary
# directory (TMPDIR); STRIP_EMIT=/path/strip_emit uses a compiled one.
[ $# -lt 2 ] || case "$2" in /*|-) ;; *) set -- "$1" "$PWD/$2" "${@:3}";; esac          # OUT as seen from where you call
set -eu -o pipefail
case ${1:-} in --all) o=2;; --box) o=3;; ?*) o=2;; *) o=9;; esac
if [ $# -lt $o ]; then echo "bash make.sh MODULE OUT, or --box BOX OUT, or --all OUT [PROCESSES]" >&2; exit 2; fi
mkdir -p "${!o}"
set -- "${@:1:o-1}" "$(cd "${!o}" && pwd)" "${@:o+1}"
cd "$(dirname "$0")"
command -v zstd > /dev/null || { echo "the program needs zstd" >&2; exit 2; }
export STRIP_EMIT=${STRIP_EMIT:-${TMPDIR:-/tmp}/strip_emit_$(id -u)_$(cat program/*.c program/*.h | cksum | tr ' ' _)}
if [ ! -x "$STRIP_EMIT" ]; then
  "${CC:-cc}" -O2 -ffp-contract=off -w -o "$STRIP_EMIT.$$" program/strip_emit.c -lflint -lgmp -lm || { echo "the program needs a C compiler, FLINT 3 and GMP; CC=... names a compiler" >&2; exit 2; }
  mv "$STRIP_EMIT.$$" "$STRIP_EMIT"
fi
exec "${PYTHON:-python3}" -I -B program/make_text.py "$@"
