#!/bin/bash
# bash make.sh MODULE OUT   writes the Lean text of MODULE to OUT/<path of the module>.lean
# Needs a C compiler, FLINT 3, GMP, zstd and python3.  The C program is compiled at the first call (CC=clang bash make.sh .. takes another compiler); STRIP_EMIT=/path/strip_emit uses a compiled one.
set -eu -o pipefail
mkdir -p "$2"
out=$(cd "$2" && pwd)
m=$1
cd "$(dirname "$0")"
export STRIP_EMIT=${STRIP_EMIT:-${TMPDIR:-/tmp}/strip_emit_$(id -u)_$(cat program/*.c program/*.h | cksum | tr ' ' _)}
if [ ! -x "$STRIP_EMIT" ]; then "${CC:-cc}" -O2 -ffp-contract=off -w -o "$STRIP_EMIT.$$" program/strip_emit.c -lflint -lgmp -lm; mv "$STRIP_EMIT.$$" "$STRIP_EMIT"; fi
exec python3 -I -B program/make_text.py "$m" "$out"
