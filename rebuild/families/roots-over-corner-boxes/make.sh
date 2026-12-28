#!/bin/bash
# bash make.sh MODULE OUT              the Lean text of MODULE at OUT/<path>.lean
# bash make.sh --light OUT [LANES]     all texts but the certificate files;    --all OUT [LANES] [K/N]   all texts of the tables, or share K of N, K from 0 to N-1;    --list LIST OUT [LANES]   the modules of a list
# Needs python3 with numpy and mpmath (PYTHON=... names another interpreter), zstd and, for the first call, gcc and g++ with GMP and quadmath: it compiles three helper programs and a small library once,
# into a folder of the temporary directory (TMPDIR), never into this folder.  HELPERS=... names a folder where they are compiled already.
H=$(cd "$(dirname "$0")" && pwd); export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1; S=$H/program
if [ -z "${HELPERS:-}" ]; then
  T=${TMPDIR:-/tmp}; HELPERS=$T/roots-over-corner-boxes.$(id -u).$(cat "$S/newton.cpp" "$S/radius.c" "$S/second.c" "$S/linear.c" | sha256sum | cut -c1-16)
  if [ ! -d "$HELPERS" ]; then      # compiled apart, put in place in one step: calls may run side by side
    C=$(mktemp -d "$T/compile.XXXXXX") && g++ -O3 -std=c++17 -ffp-contract=off -o "$C/newton" "$S/newton.cpp" -lquadmath && gcc -O2 -o "$C/radius" "$S/radius.c" -lgmp && gcc -O2 -o "$C/second" "$S/second.c" -lgmp && gcc -O2 -ffp-contract=off -shared -fPIC -o "$C/linear.so" "$S/linear.c" -lm || { echo "the helper programs were not compiled" >&2; [ -z "$C" ] || rm -r "$C"; exit 1; }
    mv -T "$C" "$HELPERS" 2>/dev/null || rm -r "$C"
  fi
  [ -O "$HELPERS" ] || { echo "$HELPERS belongs to another user: name a folder in HELPERS" >&2; exit 1; }
fi
[ -x "$HELPERS/newton" ] && [ -x "$HELPERS/radius" ] && [ -x "$HELPERS/second" ] && [ -f "$HELPERS/linear.so" ] || { echo "no helper programs in $HELPERS" >&2; exit 1; }
export NEWTON=$HELPERS/newton RADIUS=$HELPERS/radius SECOND=$HELPERS/second LINEAR=$HELPERS/linear.so; P=${PYTHON:-python3}
case $1 in --light|*.RG.*|*.RS.*|*.L.*) ;; *) "$P" -c "import mpmath, numpy" 2> /dev/null || { echo "the certificate files (LK) need the Python packages numpy and mpmath; PYTHON names another interpreter" >&2; exit 1; };; esac
case $1 in
  --light|--all) mkdir -p "$2"; "$P" "$S/make.py" "$1" "$(cd "$2" && pwd)" "${3:-8}" ${4:+"$4"};;
  --list) L=$(readlink -f "$2"); mkdir -p "$3"; "$P" "$S/make.py" --list "$L" "$(cd "$3" && pwd)" "${4:-8}";;
  *) mkdir -p "$2"; "$P" "$S/make.py" "$1" "$(cd "$2" && pwd)";;
esac
