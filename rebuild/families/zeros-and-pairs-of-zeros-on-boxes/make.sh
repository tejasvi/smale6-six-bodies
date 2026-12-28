#!/bin/bash
# bash make.sh MODULE OUT       writes the Lean text of one module LBHPT.<tree>.<zero>C<k> or LBHPT.<tree>.P<box> to OUT/LBHPT/<tree>/<file>.lean
# bash make.sh --tree TREE OUT  writes all modules of one tree
# needs a C compiler and the library GMP with its header (Debian: libgmp-dev), python3, for the pairs with numpy (byte for byte: version 2.5.3), and the program zstd.  PYTHON names another interpreter.
# The programs are compiled once, into build/ here, or into OUT/.build when this folder cannot be written.  NUMBERS names a folder that has them already.
set -eu; H=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd); P=${PYTHON:-python3}; O=${!#}
if [ -z "${NUMBERS:-}" ]; then
  NUMBERS=$H/build; if [ ! -d "$NUMBERS" ]; then
    T=$(mktemp -d "$H/build.XXXXXX" 2> /dev/null) || { mkdir -p "$O"; O=$(cd "$O" && pwd); NUMBERS=$O/.build; [ -d "$NUMBERS" ] || T=$(mktemp -d "$O/.build.XXXXXX"); }
  fi
  if [ ! -d "$NUMBERS" ]; then
    trap 'rm -rf "$T"' EXIT      # nothing half finished stays
    C="${CC:-cc} -O2 -march=x86-64-v2 -mtune=generic -ffp-contract=off -w"; L="$H/program/library.c"; D="$H/program/complex_steps.c"
    $C -DFMA_LIBRARY -fPIC -shared -o "$T/library.so" "$L" -lm; $C -fPIC -shared -o "$T/linear.so" "$H/program/linear.c" -lm
    $C -DFMA_LIBRARY -o "$T/numbers" "$H/program/numbers.c" "$L" "$D" -lm -lgmp & a=$!
    $C -DFMA_LIBRARY -o "$T/plain" "$H/program/certificates.c" "$L" "$D" -lm -lgmp & b=$!
    zstd -dcq "$H/program/certificates_fused.s.zst" > "$T/fused.s"; $C -o "$T/fused" "$T/fused.s" "$L" "$D" -lm -lgmp; rm "$T/fused.s"
    wait $a; wait $b; mv -T "$T" "$NUMBERS" 2> /dev/null || true      # one step; another call may have been faster
    rm -rf "$T"; trap - EXIT
  fi
fi
export NUMBERS LINEAR=$NUMBERS/linear.so
L=$NUMBERS/library.so; case $L in *[[:space:]:]*) T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cp "$L" "$T/"; L=$T/library.so;; esac      # LD_PRELOAD takes no path with a space in it
LD_PRELOAD="$L${LD_PRELOAD:+:$LD_PRELOAD}" "$P" -B "$H/program/write_certificates.py" "$@"
