#!/bin/bash
# bash make.sh MODULE OUT                      writes the Lean text of MODULE to OUT/<path of the module>.lean
# bash make.sh --names FILE OUT [PROCESSES]    the texts of all modules named in FILE, one a line
# bash make.sh --all OUT [PROCESSES]           all texts
# Needs a C compiler (CC=... names one), FLINT 3, GMP, zstd and Python 3.8 or newer (PYTHON=... names one).  The C program is compiled at the first call, into the temporary
# directory (TMPDIR), and writes the samples once more as a test; STRIP_EMIT=/path/strip_emit uses a compiled one.
set -eu -o pipefail
case ${1:-} in --names) o=3;; -h|--help|'') o=99;; *) o=2;; esac
if [ $# -lt $o ]; then echo "bash make.sh MODULE OUT, or --names FILE OUT [PROCESSES], or --all OUT [PROCESSES]" >&2; exit 2; fi
if [ "$1" = --names ]; then f=$(realpath "$2"); set -- "$1" "$f" "${@:3}"; fi
mkdir -p "${!o}"
set -- "${@:1:o-1}" "$(cd "${!o}" && pwd)" "${@:o+1}"
cd "$(dirname "$0")"
command -v zstd > /dev/null || { echo "the program needs zstd" >&2; exit 2; }
export PYTHONUTF8=1
if [ -z "${STRIP_EMIT:-}" ]; then
  e=${TMPDIR:-/tmp}/strip_emit_$(id -u)_$(cat program/*.c program/*.h | cksum | tr ' ' _)
  if [ ! -x "$e" ]; then
    "${CC:-cc}" -O2 -ffp-contract=off -w -o "$e.$$" program/strip_emit.c -lflint -lgmp -lm || { echo "the program needs a C compiler, FLINT 3 and GMP; CC=... names a compiler" >&2; exit 2; }
    STRIP_EMIT=$e.$$ "${PYTHON:-python3}" -I -B program/make_text.py --test || exit 3
    mv "$e.$$" "$e"
  fi
  STRIP_EMIT=$e
fi
export STRIP_EMIT
exec "${PYTHON:-python3}" -I -B program/make_text.py "$@"
